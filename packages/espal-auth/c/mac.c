/*
 * Copyright (c) 2026 Christian Murphy. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Christian Murphy
 */

/* HMAC-SHA384 and a comparison that takes the same time for equal lengths, both from OpenSSL. */

#include <lean/lean.h>
#include <limits.h>
#include <openssl/crypto.h>
#include <openssl/evp.h>
#include <openssl/hmac.h>
#include <string.h>

#define MAC_SIZE 48

/* The MAC of `message` under `key`. OpenSSL takes the key length as an `int`, and fails only on
 * an allocation failure, so either case stops the process instead of returning a wrong MAC. */
LEAN_EXPORT lean_obj_res espal_hmac_sha384(b_lean_obj_arg key, b_lean_obj_arg message) {
  size_t key_size = lean_sarray_size(key);
  if (key_size > INT_MAX) {
    lean_internal_panic("espal_hmac_sha384: the key is too long");
  }
  lean_obj_res out = lean_alloc_sarray(1, MAC_SIZE, MAC_SIZE);
  unsigned int size = 0;
  if (HMAC(EVP_sha384(), lean_sarray_cptr(key), (int)key_size, lean_sarray_cptr(message),
           lean_sarray_size(message), lean_sarray_cptr(out), &size) == NULL ||
      size != MAC_SIZE) {
    lean_internal_panic("espal_hmac_sha384: OpenSSL failed");
  }
  return out;
}

/* Whether `a` and `b` hold the same bytes. The time depends on their lengths alone. */
LEAN_EXPORT uint8_t espal_bytes_same(b_lean_obj_arg a, b_lean_obj_arg b) {
  size_t size = lean_sarray_size(a);
  if (size != lean_sarray_size(b)) {
    return 0;
  }
  return CRYPTO_memcmp(lean_sarray_cptr(a), lean_sarray_cptr(b), size) == 0;
}
