import Problem5.Work.Q004

namespace Problem5.Work.Q033SmallObservers

/-!
  A first positive-recursive graph survivor from the exhaustive Q033 search.

  The term is the fixed observer `L = λk. k I` applied to

    V = λz. λa. a (λb. b (a z)).

  Its Q004 graph is positive recursive and passes the unfold-only role
  filter.  The certificate below is the independently replayed finite
  System-F certificate: the inner `a` binder is assigned `∀X.X` (the
  `.bot` constructor), so its two occurrences may instantiate independently.
  `Q004.closedCertificate` turns the checked certificate into an
  `Omega.Typable` proof.
-/

def firstPositive : Term :=
  .app
    (.lam (.app (.var 0) (.lam (.var 0))))
    (.lam (.lam (.app (.var 0)
      (.lam (.app (.var 0) (.app (.var 1) (.var 2)))))))

def firstPositiveCertificate : Q004.Certificate :=
  (.app (.arr .bot .bot)
    (.lam (.arr (.arr .bot .bot) (.arr .bot .bot))
      (.app (.arr .bot .bot)
        (.var 0 (.arr (.arr .bot .bot) (.arr .bot .bot)))
        (.lam .bot (.var 0 .bot))))
    (.lam (.arr .bot .bot)
      (.lam .bot
        (.app .bot
          (.var 0 (.arr (.arr (.arr .bot .bot) .bot) .bot))
          (.lam (.arr .bot .bot)
            (.app .bot
              (.var 0 (.arr .bot .bot))
              (.app .bot
                (.var 1 (.arr (.arr .bot .bot) .bot))
                (.var 2 (.arr .bot .bot)))))))))

theorem firstPositiveCertificateAccept :
    firstPositiveCertificate.accept [] = true := by
  native_decide

theorem firstPositiveFomega : Omega.Typable firstPositive := by
  exact Q004.closedCertificate firstPositiveCertificate rfl
    firstPositiveCertificateAccept

end Problem5.Work.Q033SmallObservers
