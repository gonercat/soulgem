typedef struct { int m_rc; unsigned m_cs_sz:16; unsigned m_other:8; unsigned m_tag:8; } lean_object;

void abort(void);
int atexit(void (*f)(void));
void _exit(int status);
void lean_initialize_runtime_module(void);
void lean_io_result_show_error(lean_object* r);
lean_object* runtime_initialize_Lean_Expr(unsigned char builtin);
lean_object* runtime_initialize_Lean_Compiler_NameDemangling(unsigned char builtin);
void _ZN4lean15save_stack_infoEb(_Bool main_thread);
void _ZN4lean15initialize_nameEv(void);
void _ZN4lean16initialize_levelEv(void);
void _ZN4lean15initialize_exprEv(void);

static _Bool initialized = 0;
static _Bool committed = 0;
static int verdict = 2;

static void exit_guard(void) { if (!committed) _exit(2); }

__attribute__((constructor)) static void sg_guard_init(void) { if (atexit(exit_guard) != 0) abort(); }

/* _Exit runs no atexit handler; lean_internal_panic leaves through it */
void __real__Exit(int status);
void __wrap__Exit(int status) { (void)status; __real__Exit(verdict); }

unsigned sg_commit_verdict(unsigned code) { verdict = (int)code; committed = 1; return code; }

void __wrap_lean_initialize(void) {
  if (initialized) return;
  initialized = 1;
  _ZN4lean15save_stack_infoEb(1);
  lean_initialize_runtime_module();
  _ZN4lean15initialize_nameEv();
  lean_object* r = runtime_initialize_Lean_Expr(1);
  if (r->m_tag != 0) { lean_io_result_show_error(r); abort(); }
  _ZN4lean16initialize_levelEv();
  _ZN4lean15initialize_exprEv();
  /* linked by the runtime's panic backtrace (lean_demangle_bt_line_cstr) */
  r = runtime_initialize_Lean_Compiler_NameDemangling(1);
  if (r->m_tag != 0) { lean_io_result_show_error(r); abort(); }
}
