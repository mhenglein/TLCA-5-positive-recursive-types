# A strict System F typing of the original term

**Established.** `Q085ClosedOriginal.original` proves C110. `mustCapture` gives the corresponding necessary condition on a two-head separator. Both preserve the raw term. No contraction or typing of the reduct enters the theorem's assumptions. [Claim and quantifiers](../../../claims/C110.md) · [Proof outline](proof-outline.md)

The construction uses the whole term's selection at each occurrence. After the distinguished binder, the caller may request any proper tail type r, using the fixed prefix depth D = nodes W. A first version instead asked for every D, including zero. This asked a side argument that captures the distinguished binder to work with an insufficient declaration. Fixing the depth and retaining the actual binder stack supplies exactly the assumptions of finite argument synthesis. The terminal pending count is at most D by structural induction. [Complete proof](../../../../formal/Problem5/Work/Q085ClosedOriginal.lean) · [Earlier replay](../mixed-scheme/attempt.md)

An independent graph check uses the client λa.(λx.x a) W. Its starting value is the closed mutual-application term λf g r.r (f g) (g f). Nine depths and five choices of W give 45 distinct test inputs. They include nested head redexes, repeated use of a passed value, and a side argument that refers to a binder created before an inner application. All 45 require recursive source typing in the graph check, have exactly two conflicting heads and have a link. The check compares the raw binder with the selected frame. The universal typing proof handles every qualifying W, including operands beyond these tests.

```sh
python3 -E -B research/work/Q085/closed-original/check_graphs.py
python3 scripts/check_formal.py
```

The next case allows W to use a variable bound outside its own occurrence. Its terminal variable can then be external to the computed frame list. [Q091](../../../questions/Q091.md)
