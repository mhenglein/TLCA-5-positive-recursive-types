# Q099 client protocol: proof outline

## Target

Give the client a finite protocol for one supplied declaration.  A protocol
ends in a package, may skip ordinary inputs, and may require a constrained
input whose actual term has some finite package type.  The strict System F
declaration must remain unchanged while each input is consumed.

## Shared syntax

`Protocol.package n` is the terminal `packageTy n`.  `Protocol.skip p` is a
single ordinary input followed by `p`, represented by `prefixTy 1 (ty p)`.
`Protocol.constrained D p` is a polymorphic input accepting
`prefixTy D R` for any `R`, followed by the residual type of `p`; its result
does not mention `R`.

`Trace low p us q` records a finite prefix of client applications.  A skip
stores no extra condition.  A constrained step stores `low u`; the caller
supplies a proof that every such term has a package type.  The replay theorem
types `apps f us` at `ty q` in the original context.

## Proof route

1. Prove protocol types are proper and closed under arbitrary constructor
   substitutions.
2. Prove one skip step by instantiating its prefix with the actual argument
   type.
3. Prove one constrained step by opening `packageTy n` to the required
   `prefixTy D R`, splitting on `n < D`, and instantiating the polymorphic
   input.  The residual type is independent of `R`.
4. Replay `Trace` by induction and replay an arbitrary package tail with the
   finite package-step lemma already used by Q080/Q081.
5. Keep the protocol layer independent of the Q091 marked-environment
   extension.  The graph/supplier worker can instantiate `Trace.replay` from
   its pending-list theorem when it extends C117's reconstruction.  A local
   Q091 `EnvExtra` experiment was checked separately but is deliberately not
   part of this client commit: old supplied-value callbacks cannot in general
   be applied to an environment containing a new protocol declaration.

## Boundaries

This module proves the client transport.  It does not claim that every open
supplier admits a finite protocol, does not prove the graph existence of the
constrained-input certificate, and does not instantiate the pending-list
callback for C117.  That instantiation remains the supplier worker's
responsibility.

## Checked API

* `Protocol.proper`, `skipStep`, `constrainedStep`.
* `Trace.done`, `Trace.skip`, `Trace.constrained` and `replay`.
* `packageTail` and `replayThenPackage`.
