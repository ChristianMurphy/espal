import Lake

open System Lake DSL

package «espal-auth» where
  version := v!"0.0.1"
  description := "Sessions, passwords, OpenID Connect and permissions for Espal"
  license := "Apache-2.0"

require «espal-core» from ".." / "espal-core"

require «espal-json» from ".." / "espal-json"

input_file mac.c where
  path := "c" / "mac.c"
  text := true

target mac.o pkg : FilePath := do
  let source ← mac.c.fetch
  let leanInclude ← getLeanIncludeDir
  buildO (pkg.buildDir / "c" / "mac.o") source #["-I", leanInclude.toString]
      #["-fPIC", "-O2", "-Wall", "-Werror"] "cc" getLeanTrace

target libespalmac pkg : FilePath := do
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "espalmac") #[← mac.o.fetch]

/-- OpenSSL's shared libcrypto by its path, since a library directory would bring in the system
glibc. The system compiler knows where it is. -/
target libcrypto : FilePath :=
  Job.async do
    let out ← captureProc { cmd := "cc", args := #["-print-file-name=libcrypto.so"] }
    return (out.trimAscii.toString : FilePath)

/-- libcrypto uses newer glibc symbols than the glibc Lean links with, so a program that imports
this library has to link with `-Wl,--allow-shlib-undefined`. -/
@[default_target] lean_lib EspalAuth where
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`linter.missingDocs, true⟩]
  moreLinkObjs := #[libespalmac, libcrypto]
