void lean_internal_set_thread_stack_size(__SIZE_TYPE__ bytes);
#ifdef _WIN32
int _putenv_s(const char* name, const char* value);
#define SG_SETENV(n, v) _putenv_s(n, v)
#else
int setenv(const char* name, const char* value, int overwrite);
#define SG_SETENV(n, v) setenv(n, v, 1)
#endif

#define SG_STACK_KB "4194304"
#define SG_STACK_BYTES ((__SIZE_TYPE__)4194304 * 1024)

__attribute__((constructor)) static void sg_stack_init(void) {
  SG_SETENV("LEAN_MAIN_USE_THREAD", "1");
  SG_SETENV("LEAN_STACK_SIZE_KB", SG_STACK_KB);
  lean_internal_set_thread_stack_size(SG_STACK_BYTES);
}
