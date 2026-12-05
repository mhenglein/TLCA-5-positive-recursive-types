# Q025 proof outline

Fix ⊥ = ∀X:*.X. Normalize a closed proper input U and strip all initial universal binders. The remaining constructor has either an arrow head or a bound-variable head. Define the test by inspecting syntax, stopping immediately on an arrow and following each initial universal. Only constructor β-conversion is used.

**Variable head.** Instantiate every binder of kind κ by a closed constructor that ignores its arguments and returns ⊥. A neutral application of result kind κ now converts to that same constant at κ. At ground kind it converts to ⊥. Specializing ⊥ gives any requested result.

**Arrow head.** Being an arrow under universal binders, up to β-conversion, is preserved by substitution and by each typing rule for a variable. Exposing a universal uses confluence on the two known heads. The variable bound by ⊥ cannot convert to an arrow or a universal. Thus this input never yields ⊥.

Use the checked identity-to-variable equivalence to read each conclusion back as a judgment on the literal identity. Check both cases at higher and ground kinds. A fixed input that misses ⊥ can still yield many other result types. This classification alone does not establish that a positive term separates the systems.
