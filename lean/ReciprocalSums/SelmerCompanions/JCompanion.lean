import ReciprocalSums.SelmerCompanions.JKernel
import ReciprocalSums.SelmerCompanions.JQuarter
import ReciprocalSums.SelmerCompanions.JLocal
import ReciprocalSums.QuadraticTwists.Descent

/-!
# Vanishing of the actual two-power Selmer group of the companion

The proof uses the exact local kernel, the product formula, and
explicit torsion representatives. No Birch and Swinnerton-Dyer
assertion or Selmer parity assertion is required here.
-/
noncomputable section
namespace ReciprocalSums.SelmerCompanions
open ReciprocalSums.Arithmetic.Twisted ReciprocalSums.Ordinary
open scoped Classical
variable {K ℓ : ℕ} [hℓ : Fact ℓ.Prime] {ε m D : ℚ}

theorem sample_realize (s : ReciprocalSums.EllipticCurves.Sample K ε m) (hd : D≠0)
    (x : primaryH m D) (hx : x+x=0) :
    ∃ (F : primaryZ m D) (u v : ℚ),
      F.val+F.val=0 ∧ Realizes F.val u v ∧ primaryClass m D F=x := by
  obtain ⟨hm,hl,-⟩ := s.gates
  obtain ⟨F,hF,hx'⟩ := primary_recover hm.ne' hl.ne hd x hx
  obtain ⟨u,v,h⟩ := realizes_exists hm.ne' hl.ne hd (sample_independent s).1 hF
  exact ⟨F,u,v,hF,h,hx'⟩

theorem companion_zero (s : ReciprocalSums.EllipticCurves.Sample K ε m) (h : Companion (1-m) m ℓ)
    {x : primaryH m (ℓ:ℚ)} (hx : x+x=0) (hc : x ∈ SelInf m ℓ) : x=0 := by
  obtain ⟨hm,hl,-⟩ := s.gates
  have hd : (ℓ:ℚ)≠0 := Nat.cast_ne_zero.mpr hℓ.out.ne_zero
  obtain ⟨F,u,v,hF,hv,rfl⟩ := sample_realize s hd x hx
  have hg : Everywhere (1-m) m ℓ u v := by
    constructor
    · simpa only [Rat.cast_natCast] using real_local hm.ne' hl.ne hd hF hv hc
    intro p hp
    simpa only [Rat.cast_natCast] using padic_local hm.ne' hl.ne hd hF hv hc p
  rcases companion_descent s h hv.norm_ne hg with hs|hs
  · exact hv.kill_one hm.ne' hl.ne hd hF hs
  obtain ⟨R,hR,hr,hr'⟩ := negative_scalar hm.ne' hl.ne hd
  exact hv.kill hm.ne' hl.ne hd hF hR hr hr' hs

theorem companion_trivial (s : ReciprocalSums.EllipticCurves.Sample K ε m) (h : Companion (1-m) m ℓ) :
    Subsingleton (SelInf m (ℓ:ℚ)) := by
  have hz (n : ℕ) (x : SelInf m (ℓ:ℚ)) (hx : (2:ℕ)^n • x=0) : x=0 := by
    induction n generalizing x with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ,mul_smul,two_smul] at hx
      have h₂ := ih (x+x) hx
      exact Subtype.ext (companion_zero s h (congrArg Subtype.val h₂) x.property)
  have h0 (x : SelInf m (ℓ:ℚ)) : x=0 := by
    obtain ⟨n,hn⟩ := selinf_primary x
    exact hz n x hn
  exact ⟨fun x y => (h0 x).trans (h0 y).symm⟩

end ReciprocalSums.SelmerCompanions
