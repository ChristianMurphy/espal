/*
 * Copyright (c) 2026 Christian Murphy. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Christian Murphy
 */

/* HMAC-SHA384, key derivation with it, and a comparison that takes the same time for equal
 * lengths, all from OpenSSL. */

#include <lean/lean.h>
#include <limits.h>
#include <openssl/core_names.h>
#include <openssl/crypto.h>
#include <openssl/evp.h>
#include <openssl/hmac.h>
#include <openssl/kdf.h>
#include <openssl/params.h>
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

/* The key that `root` gives for `label`, by the counter-mode KDF of NIST SP 800-108 with
 * HMAC-SHA384. The KDF's input is a 32-bit counter, the label, a zero byte and the output length
 * in bits as 32 bits. OpenSSL takes no empty root, so one gives no bytes. Any other failure stops
 * the process instead of returning a wrong key. */
LEAN_EXPORT lean_obj_res espal_kbkdf_sha384(b_lean_obj_arg root, b_lean_obj_arg label) {
  if (lean_sarray_size(root) == 0) {
    return lean_alloc_sarray(1, 0, 0);
  }
  EVP_KDF *kdf = EVP_KDF_fetch(NULL, "KBKDF", NULL);
  EVP_KDF_CTX *context = kdf == NULL ? NULL : EVP_KDF_CTX_new(kdf);
  if (context == NULL) {
    lean_internal_panic("espal_kbkdf_sha384: OpenSSL has no KBKDF");
  }
  OSSL_PARAM params[] = {
      OSSL_PARAM_construct_utf8_string(OSSL_KDF_PARAM_MODE, "counter", 0),
      OSSL_PARAM_construct_utf8_string(OSSL_KDF_PARAM_MAC, "HMAC", 0),
      OSSL_PARAM_construct_utf8_string(OSSL_KDF_PARAM_DIGEST, "SHA2-384", 0),
      OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_KEY, lean_sarray_cptr(root),
                                        lean_sarray_size(root)),
      OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_SALT, lean_sarray_cptr(label),
                                        lean_sarray_size(label)),
      OSSL_PARAM_construct_end()};
  lean_obj_res out = lean_alloc_sarray(1, MAC_SIZE, MAC_SIZE);
  if (EVP_KDF_derive(context, lean_sarray_cptr(out), MAC_SIZE, params) <= 0) {
    lean_internal_panic("espal_kbkdf_sha384: OpenSSL failed");
  }
  EVP_KDF_CTX_free(context);
  EVP_KDF_free(kdf);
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
