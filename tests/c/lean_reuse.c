// Shows why `tsan.supp` exists. No thread here shares a Lean object with another. Some threads
// make and free objects, while one keeps taking new memory. Lean's allocator hands the freed
// memory to that thread. The allocator is in Lean's shared runtime, which isn't built with
// ThreadSanitizer, so the sanitizer never sees the free and reports the reuse as a race.
//
// `tests/sanitize.sh` runs this with the suppressions, where it must stay silent. Without them
// it reports races in the functions the file lists.
#include <lean/lean.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>

extern void lean_initialize_runtime_module(void);
extern void lean_initialize_thread(void);
extern void lean_finalize_thread(void);

#define FREERS 8
#define FREED 20000
#define KEPT 1000000

// One of each kind of object the binding and its stress program make.
static lean_object *make(int i) {
  switch (i % 4) {
  case 0:
    return lean_mk_string("stress");
  case 1:
    return lean_mk_string_from_bytes("select $1::int", 14);
  case 2: {
    lean_object *row = lean_mk_empty_array();
    lean_object *cell = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(cell, 0, lean_mk_string("1"));
    return lean_array_push(row, cell);
  }
  default:
    return lean_io_result_mk_ok(lean_box(0));
  }
}

// Reads an object the way the stress program reads an answer.
static size_t read(lean_object *o, int i) {
  switch (i % 4) {
  case 0:
  case 1:
    return (size_t)lean_string_cstr(o)[0];
  case 2:
    return lean_array_size(o) + (size_t)lean_obj_tag(lean_array_get_core(o, 0));
  default:
    return (size_t)lean_io_result_is_ok(o);
  }
}

static void *churn(void *p) {
  int count = *(int *)p;
  lean_initialize_thread();
  lean_object **made = malloc((size_t)count * sizeof *made);
  if (made == NULL) exit(1);
  size_t sum = 0;
  for (int i = 0; i < count; i++) made[i] = make(i);
  for (int i = 0; i < count; i++) sum += read(made[i], i);
  for (int i = 0; i < count; i++) lean_dec(made[i]);
  free(made);
  lean_finalize_thread();
  return (void *)sum;
}

int main(void) {
  lean_initialize_runtime_module();
  pthread_t freers[FREERS], keeper;
  int freed = FREED, kept = KEPT;
  if (pthread_create(&keeper, NULL, churn, &kept)) return 1;
  for (int i = 0; i < FREERS; i++)
    if (pthread_create(&freers[i], NULL, churn, &freed)) return 1;
  pthread_join(keeper, NULL);
  for (int i = 0; i < FREERS; i++) pthread_join(freers[i], NULL);
  printf("lean_reuse: done\n");
  return 0;
}
