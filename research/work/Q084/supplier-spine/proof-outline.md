# Find the selected parameter before reducing the supplier

Coordinator on [issue #86](https://github.com/mhenglein/positive-recursive-types/issues/86), base `8221849d0531bfbd4d6f2d6b7040029dd9462171`. Start at a selected closed W of a closed positive two-conflict redex with a surviving link. Follow function children and lambda bodies. Count pending calls. List, in order, each lambda reached with no call pending, together with its head, binder and result vertices. The syntactic walk always ends at a variable.

1. C097 excludes selection at every binder consumed on this walk. Binder lookup and closure of W place the selected terminal variable among the listed inputs.
2. Give each vertex its value in a positive source assignment. With p calls pending after i listed lambdas, p outputs from the current value equal i outputs from W. A function step increments p. A lambda consumes one pending call or adds exactly one listed lambda. At the terminal this gives a direct equation relating the returned variable to the output after all listed lambdas.
3. C095's semantic period argument makes the head at the terminal binder different from every other listed head. A second selected listed binder would produce a third conflict besides the outer lambda and the terminal binder's lambda.
4. Replay concrete mixed-spine examples. This is the structural part of the full shared-declaration proof. Its separate typing step must consume each actual pending argument and rebuild each original application.
