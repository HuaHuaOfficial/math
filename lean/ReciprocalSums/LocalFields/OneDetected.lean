import ReciprocalSums.LocalFields.OneFrob
import ReciprocalSums.LocalFields.OneMatrix

/-! Every arithmetic Frobenius above the tested prime lies in the
quadratic stabilizer and is detected by the same quartic quotient. -/

set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.OnePlace
open NumberField Ideal ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.TateModule Filter
open scoped Classical Topology

variable {δ ω y : ZI} {q d : ℕ} [Fact q.Prime] {a b : ℤ}

theorem frob_in_base (hr : δ^2= -(d:ZI)) (hq : ¬q∣2) (hs : q∣d+1)
    {g : GI} (hf : AbsoluteFrob q g) : g ∈ base δ := by
  obtain ⟨k,hk,hc,ρ,hρ⟩ := hf.field
  have he : (d:k)+1=0 := by
    simpa using (CharP.cast_eq_zero_iff k q (d+1)).mpr hs
  apply (residue_square ρ hρ hq _ _ (one_ne_zero (α:=ZMod q))).mpr ⟨1,(one_mul _).symm⟩
  · rw [hr,smul_neg,i_nat]
  rw [map_one,←map_pow,hr,map_neg,map_natCast]
  linear_combination he

def Detected [hn : (base δ).Normal] (A : OneSide δ ω) (q : ℕ) : Prop :=
  (∀ g : GI, AbsoluteFrob q g → g∈base δ) ∧
  (∀ g : base δ, AbsoluteFrob q g.val → shave 2 (A.character g)≠1 ∧ A.character g≠1) ∧
  (∃ g : base δ, AbsoluteFrob q g.val ∧ A.character g≠1)

theorem OneSide.detected [hn : (base δ).Normal] (A : OneSide δ ω)
    (P : PrimaryPair d a b δ ω y) (hq : ¬q∣2) (hd : q∣d+1) (hs : Opposed q a b) :
    Detected A q := by
  have ht : ∀ g : base δ, AbsoluteFrob q g.val → shave 2 (A.character g)≠1 ∧
      A.character g≠1 := by
    intro g hg
    have h := A.frob_nonzero P hq hs g hg
    exact ⟨h,fun hh => h (by rw [hh,map_one])⟩
  refine ⟨fun _ => frob_in_base P.root hq hd,ht,?_⟩
  obtain ⟨Q,hQ,hc⟩ := prime_above (Fact.out : q.Prime)
  obtain ⟨σ,hσ⟩ := abs_frob_at (p:=q) Q
  have hf : AbsoluteFrob q σ := ⟨Q,hQ,hc,hσ⟩
  let g : base δ := ⟨σ,frob_in_base P.root hq hd hf⟩
  exact ⟨g,hf,(ht g hf).2⟩

end ReciprocalSums.OnePlace
