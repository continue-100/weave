use std::env;
use std::path::PathBuf;

fn main() {
    println!("cargo::rustc-check-cfg=cfg(weave_testnet)");

    const RANDOMX_DIR: &str = "randomx";
    let header_path = format!("{}/src/randomx.h", RANDOMX_DIR);

    // 1. Tell Cargo to rerun this script if the RandomX header changes.
    println!("cargo:rerun-if-changed={}", header_path);
    println!("cargo:rerun-if-changed={}/CMakeLists.txt", RANDOMX_DIR);

    // 2. Build librandomx using CMake.
    // For consensus-critical applications, compiling from a known-good git
    // submodule ensures build reproducibility across all nodes.
    let dst = cmake::Config::new(RANDOMX_DIR)
        .define("BUILD_SHARED_LIBS", "OFF") // Force static linking
        .profile("Release") // RandomX requires heavy optimization
        .build();

    // 3. Link the compiled RandomX static library.
    println!("cargo:rustc-link-search=native={}/lib", dst.display());
    // In some CMake configurations, the output lib directory is lib64
    println!("cargo:rustc-link-search=native={}/lib64", dst.display());
    println!("cargo:rustc-link-lib=static=randomx");

    // 4. Link the required C++ standard library.
    let target = env::var("TARGET").expect("TARGET environment variable not set");
    if target.contains("apple") || target.contains("freebsd") {
        println!("cargo:rustc-link-lib=c++");
    } else if target.contains("linux")
        || target.contains("windows-gnu")
        || target.contains("android")
    {
        println!("cargo:rustc-link-lib=stdc++");
    }

    // 5. Generate bindings using bindgen.
    let bindings = bindgen::Builder::default()
        .header(header_path)
        // Strict Allowlisting: Only generate bindings for RandomX types and functions.
        // This is crucial for consensus code to prevent pulling in arbitrary system C definitions
        // that could vary across platforms and break determinism.
        .allowlist_function("randomx_.*")
        .allowlist_type("randomx_.*")
        .allowlist_var("RANDOMX_.*")
        // Enums as Rust enums for safer FFI usage
        .rustified_enum("randomx_flags")
        // Use core instead of std to support no_std environments if needed
        .use_core()
        // Generate layout tests to ensure C/Rust ABI compatibility (important for consensus)
        .layout_tests(true)
        // Invalidate the built crate whenever any of the included header files changed.
        .parse_callbacks(Box::new(bindgen::CargoCallbacks::new()))
        .generate()
        .expect("Unable to generate RandomX bindings");

    // 6. Write the bindings to the $OUT_DIR/bindings.rs file.
    let out_path = PathBuf::from(env::var("OUT_DIR").expect("make an `.envrc`?"));
    bindings
        .write_to_file(out_path.join("bindings.rs"))
        .expect("Couldn't write bindings!");
}
