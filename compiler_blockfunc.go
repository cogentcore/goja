package goja

import (
	"github.com/dop251/goja/ast"
	"github.com/dop251/goja/unistring"
)

// In non-strict code a function declared in a block is also visible as a var of the enclosing
// function (or script, or eval code), which is assigned when the declaration is evaluated
// (ECMAScript B.3.2, Block-Level Function Declarations Web Legacy Compatibility Semantics).

// blockFuncFrame is a list of lexical declarations that encloses the statements being searched
// for function declarations.
type blockFuncFrame struct {
	outer *blockFuncFrame
	// lists are the statement lists of the block (one for each clause of a switch).
	lists [][]ast.Statement
	// targets are the declarations of the head of a loop, or a catch parameter.
	targets []ast.BindingTarget
	// top is set for the outermost list, in which functions are declared as vars.
	top bool
}

type blockFuncFinder struct {
	c *compiler
	// skip returns whether the function with the given name must not be hoisted.
	skip  func(name unistring.String) bool
	names []unistring.String
	seen  map[unistring.String]struct{}
}

// hoistBlockFunctions finds the functions declared in the blocks of the given body (of a function
// or script) which are also declared as vars, and returns the names of those. The declarations
// are marked, for compileHoistedFunctionDecl to assign them to the vars.
func (c *compiler) hoistBlockFunctions(body []ast.Statement, skip func(name unistring.String) bool) []unistring.String {
	if c.scope.strict {
		return nil
	}
	f := blockFuncFinder{c: c, skip: skip}
	f.list(body, &blockFuncFrame{lists: [][]ast.Statement{body}, top: true})
	return f.names
}

func (f *blockFuncFinder) list(list []ast.Statement, frame *blockFuncFrame) {
	for _, st := range list {
		f.statement(st, frame)
	}
}

func (f *blockFuncFinder) block(b *ast.BlockStatement, frame *blockFuncFrame) {
	if b != nil {
		f.list(b.List, &blockFuncFrame{outer: frame, lists: [][]ast.Statement{b.List}})
	}
}

func (f *blockFuncFinder) statement(st ast.Statement, frame *blockFuncFrame) {
	switch st := st.(type) {
	case *ast.FunctionDeclaration:
		if !frame.top {
			f.function(st, frame.outer)
		}
	case *ast.LabelledStatement:
		f.statement(st.Statement, frame)
	case *ast.BlockStatement:
		f.block(st, frame)
	case *ast.IfStatement:
		f.ifBody(st.Consequent, frame)
		f.ifBody(st.Alternate, frame)
	case *ast.DoWhileStatement:
		f.body(st.Body, frame)
	case *ast.WhileStatement:
		f.body(st.Body, frame)
	case *ast.WithStatement:
		f.body(st.Body, frame)
	case *ast.ForStatement:
		if init, ok := st.Initializer.(*ast.ForLoopInitializerLexicalDecl); ok {
			frame = &blockFuncFrame{outer: frame, lists: [][]ast.Statement{{&init.LexicalDeclaration}}}
		}
		f.body(st.Body, frame)
	case *ast.ForInStatement:
		f.body(st.Body, forIntoFrame(st.Into, frame))
	case *ast.ForOfStatement:
		f.body(st.Body, forIntoFrame(st.Into, frame))
	case *ast.SwitchStatement:
		frame = &blockFuncFrame{outer: frame}
		for _, s := range st.Body {
			frame.lists = append(frame.lists, s.Consequent)
		}
		for _, s := range st.Body {
			f.list(s.Consequent, frame)
		}
	case *ast.TryStatement:
		f.block(st.Body, frame)
		if st.Catch != nil {
			catchFrame := frame
			// (a simple parameter may be redeclared with var, see B.3.4)
			if p, ok := st.Catch.Parameter.(ast.Pattern); ok {
				catchFrame = &blockFuncFrame{outer: frame, targets: []ast.BindingTarget{p.(ast.BindingTarget)}}
			}
			f.block(st.Catch.Body, catchFrame)
		}
		f.block(st.Finally, frame)
	}
}

func forIntoFrame(into ast.ForInto, frame *blockFuncFrame) *blockFuncFrame {
	if decl, ok := into.(*ast.ForDeclaration); ok {
		return &blockFuncFrame{outer: frame, targets: []ast.BindingTarget{decl.Target}}
	}
	return frame
}

// body is the body of a loop or of a with statement, in which a function can not be declared
// other than in a block (which is an error when it is compiled).
func (f *blockFuncFinder) body(st ast.Statement, frame *blockFuncFrame) {
	if _, ok := f.c.extractLabelled(st).(*ast.FunctionDeclaration); !ok {
		f.statement(st, frame)
	}
}

func (f *blockFuncFinder) ifBody(st ast.Statement, frame *blockFuncFrame) {
	if decl, ok := st.(*ast.FunctionDeclaration); ok {
		f.function(decl, frame) // as if it were in a block of its own
	} else if st != nil {
		f.body(st, frame)
	}
}

// function hoists the given declaration, unless a var of its name would conflict with a lexical
// declaration of the given frames, which are the ones that enclose the block it is in.
func (f *blockFuncFinder) function(decl *ast.FunctionDeclaration, frame *blockFuncFrame) {
	if decl.Function.Async || decl.Function.Generator {
		return
	}
	name := decl.Function.Name.Name
	if f.skip(name) {
		return
	}
	for ; frame != nil; frame = frame.outer {
		if f.declares(frame, name) {
			return
		}
	}
	if f.c.blockFuncs == nil {
		f.c.blockFuncs = make(map[*ast.FunctionDeclaration]struct{})
	}
	f.c.blockFuncs[decl] = struct{}{}
	if _, exists := f.seen[name]; !exists {
		if f.seen == nil {
			f.seen = make(map[unistring.String]struct{})
		}
		f.seen[name] = struct{}{}
		f.names = append(f.names, name)
	}
}

func (f *blockFuncFinder) declares(frame *blockFuncFrame, name unistring.String) (found bool) {
	check := func(n unistring.String, _ int) {
		if n == name {
			found = true
		}
	}
	for _, target := range frame.targets {
		f.c.createBindings(target, check)
	}
	for _, list := range frame.lists {
		for _, st := range list {
			switch st := f.c.extractLabelled(st).(type) {
			case *ast.LexicalDeclaration:
				for _, d := range st.List {
					f.c.createBindings(d.Target, check)
				}
			case *ast.ClassDeclaration:
				check(st.Class.Name.Name, 0)
			case *ast.FunctionDeclaration:
				if !frame.top {
					check(st.Function.Name.Name, 0)
				}
			}
			if found {
				return
			}
		}
	}
	return
}

// compileHoistedFunctionDecl compiles the evaluation of a function declaration that has been
// hoisted to the top of its block: if it is also declared as a var, that is assigned.
func (c *compiler) compileHoistedFunctionDecl(st ast.Statement) {
	decl, ok := c.extractLabelled(st).(*ast.FunctionDeclaration)
	if !ok {
		return
	}
	if _, ok := c.blockFuncs[decl]; !ok {
		return
	}
	name := decl.Function.Name.Name
	c.scope.boundNames[name].emitGet()
	s := c.scope.outer
	for s.outer != nil && !s.isFunction() && !s.variable {
		s = s.outer
	}
	if s.outer != nil {
		s.boundNames[name].emitSetP()
	} else {
		c.emit(setBlockFuncVar(name))
	}
}

// evalDeclaresLexical returns whether a var of the given name, declared by the code of a direct
// eval in a function, would conflict with a lexical declaration that encloses the eval.
func (c *compiler) evalDeclaresLexical(name unistring.String) bool {
	for s := c.ctxVM.stash; s != nil; s = s.outer {
		if idx, exists := s.names[name]; exists && idx&maskVar == 0 {
			return true
		}
		if s.isVariable() {
			break
		}
	}
	return false
}

// setBlockFuncVar assigns a function declared in a block of a script or eval code to
// its var, which is in the global object or in the stash of the function that eval is called in.
type setBlockFuncVar unistring.String

func (n setBlockFuncVar) exec(vm *vm) {
	name := unistring.String(n)
	vm.sp--
	v := vm.stack[vm.sp]
	vm.stack[vm.sp] = nil
	vm.pc++
	for s := vm.stash; s != nil; s = s.outer {
		if s.isVariable() {
			if idx, exists := s.names[name]; exists {
				s.values[idx&^maskTyp] = v
			}
			return
		}
	}
	if _, exists := vm.r.global.stash.names[name]; !exists {
		vm.r.globalObject.self.setOwnStr(name, v, false)
	}
}

// createGlobalBlockFuncVars declares the vars of the functions declared in the blocks of a script,
// other than those that can not be declared.
func (vm *vm) createGlobalBlockFuncVars(names []unistring.String, deletable bool) {
	o := vm.r.globalObject.self
	for i, name := range names {
		if _, exists := vm.r.global.stash.names[name]; !exists && (o.isExtensible() || o.hasOwnPropertyStr(name)) {
			vm.createGlobalVarBindings(names[i:i+1], deletable)
		}
	}
}
