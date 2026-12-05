# The exact lambda bound at a type

On a constructor-normal proper type, build a term with the full output-arrow prefix by introducing every arrow and generalizing at universals. Keep one free bottom variable throughout and instantiate it at the leaf. Transfer through conversion. The known bound makes this height maximal.

Apply any K arrow, or a whole K path, to such a maximizing open term. Fit the extra lambdas under the endpoint's maximum. Transfer a variable instance to K by substitution. Compare this condition with cycles by summing rank changes. To show strictness at individual domains, invert every actual arrow instance of the closed polymorphic peel domain using the existing telescope theorem.
