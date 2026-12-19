import ReciprocalSums.Diophantine.GradeAt
import ReciprocalSums.HigherOrderEstimates.Price
import ReciprocalSums.LocalEstimates.Vert
import ReciprocalSums.PrimeDistribution.Final

/-! Uniform cancellation against every bounded realization of positive step.
All reductions keep the original ReciprocalSums.Analysis.BilinearSums weight and H. Only the complexity
exponent changes, and it is chosen before H. -/
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.Analysis.VerticalCharacters Finset Filter ReciprocalSums.MeanValues.Lattice
open scoped Classical TensorProduct BigOperators
noncomputable section
namespace ReciprocalSums.Diophantine.Cmd
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200

/-- The common statement for the native input and every intermediate
nonperiodic nilsequence.  Neither cyclicity nor a new scale is required. -/
theorem cancel (r A C k : ℕ) (h1 : 1 ≤ k) (hr : k ≤ r) :
    ∀ᶠ H : ℕ in atTop, ∀ f, Realized k (loss r A C H) f →
      ‖pair H (fun n => f (fun _ => n))‖ < cost r A C H / 2 := by
  induction k, h1 using Nat.le_induction generalizing C with
  | base => exact ReciprocalSums.PrimeDistribution.Conclusion.base r A C
  | succ s hs ih =>
    have hs' : s ≤ r := Nat.le_of_succ_le hr
    have hk : 2 ≤ s+1 := Nat.succ_le_succ hs
    obtain ⟨J,hJ,hextract⟩ := ReciprocalSums.LocalEstimates.VMode.extract r A C s
    obtain ⟨d,_,_,hfreeze⟩ := ReciprocalSums.Diophantine.High.joint_frozen r A J
    obtain ⟨K,_,hlower⟩ := ReciprocalSums.PrimeDistribution.Conclusion.lower r A J d
    filter_upwards [hextract, ReciprocalSums.SynchronizedFactors.grade_at r A J (by omega),
      hfreeze, hlower, ih J hs', ih K hs'] with H he hg hf hl hJsmall hKsmall
    intro f hreal
    by_contra! hlarge
    rcases he f hreal hlarge with ⟨g,hg',hbg⟩ | hhigh
    · exact (not_lt_of_ge hbg) (hJsmall g hg')
    obtain ⟨V,_,_,_,_,_,_,n,D,T,ω,η,had,hc,hn,hη,hv,_,hne,hbig⟩ := hhigh
    have hgrade := hg (s+1) hk hr T ω had η hc hn.le hη hv hne hbig
    have hfr := hf (s+1) hk hr T ω had η hc hn.le hv hgrade
    obtain ⟨u,hu,hbu⟩ := hl s hs T.eval hfr hbig
    exact (not_lt_of_ge hbu) (hKsmall u hu)

end ReciprocalSums.Diophantine.Cmd
end
