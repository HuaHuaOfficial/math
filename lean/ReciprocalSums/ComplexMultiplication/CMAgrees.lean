import ReciprocalSums.ComplexMultiplication.CMLogPair
import ReciprocalSums.ComplexMultiplication.CMComparison
import ReciprocalSums.ComplexMultiplication.CMValuation

/-! The first two digits of each marked translation at the actual
old orientation, compared with every lift of the absolute Frobenius. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.CMCharacters
open NumberField Ideal ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.TateModule ReciprocalSums.OnePlace ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves.Center (cutGroup)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM (Parameter Split Form)
open scoped Classical

variable {q d N : ℕ} [hq : Fact q.Prime] {χ : Quad ℚ} {S : Finset ℕ}
  {R : Type} [CommRing R] [IsDedekindDomain R] [Fintype (ClassGroup R)]
  [CharZero R] [Algebra.IsQuadraticExtension ℤ R] [Module.Finite ℤ R]
  {f : Form d N} {o : ReciprocalSums.EllipticCurves.Center.Receiver.CM.Oriented R f}
  {e : R →+* ℤ_[2]} {t : ℤ_[2]}

theorem parameter_bits (P : Split R q) (hχ : Cuts (-(d:ℚ)) χ)
    (hd : d.Prime) (hm : d%16=7) (hsel : Selected d S) (hS : q∈S)
    (hh : Odd (Fintype.card (ClassGroup R)))
    (hu : ∀ y : R, IsUnit y → y=1 ∨ y= -1)
    (ht : Parameter e o (RingHom.ker P.l) t) :
    digits 2 t≠0 ∧ (digits 1 t=0 ↔ Signed q 3) := by
  have hp : q≠2 := by
    obtain ⟨_,_,_,_,_,_,hf⟩ := id hsel
    intro he
    exact (hf q hS).2.1 (by rw [he])
  obtain ⟨A,B,s,u,v,hc,hN,hA,hB,hs,h₁,h₂,he⟩ := log_pair P hd hm hp hh hu ht
  have ho := hq.out.odd_of_ne_two hp
  constructor
  · intro h
    refine ratio_high h₂ hh ho ?_ ((log_congruence hh he 2).mp h)
    intro h3
    rw [h₁]
    exact precise_square hχ hd hm hsel hS hA hB hc hh hN hs h3
  refine (log_congruence hh he 1).trans ?_
  change digits 3 (u/v).val=1 ∨ digits 3 (u/v).val= -1 ↔ _
  rw [ratio_low h₂ hh ho]
  rfl

def Agrees (x y : ℤ_[2]) : Prop :=
  x≠0 ∧ y≠0 ∧ x.valuation<2 ∧ x.valuation=y.valuation ∧
    (digits 2 x=digits 2 y ∨ digits 2 x= -digits 2 y)

theorem parameter_agrees (P : Split R q) (hχ : Cuts (-(d:ℚ)) χ)
    (hd : d.Prime) (hm : d%16=7) (hsel : Selected d S) (hS : q∈S)
    (hh : Odd (Fintype.card (ClassGroup R)))
    (hu : ∀ y : R, IsUnit y → y=1 ∨ y= -1)
    (ht : Parameter e o (RingHom.ker P.l) t)
    {φ : cutGroup χ →* ReciprocalSums.OnePlace.Dyadic} (hv : Visible (cutGroup χ) S φ)
    {g : cutGroup χ} (hg : AbsoluteFrob q g.val) : Agrees t (φ g).toAdd := by
  obtain ⟨hx,hl⟩ := parameter_bits P hχ hd hm hsel hS hh hu ht
  obtain ⟨_,_,_,_,_,_,hf⟩ := hsel
  have hd' := cut_low hχ hd (by omega) (hf q hS).2.1 φ hv.reversed hv.2.1 g hg
  have hy : digits 2 (φ g).toAdd≠0 := ((hv.2.2.2.2.2 q hS).2.1 g hg).1
  have he := hl.trans hd'.symm
  exact ⟨(nontrivial_two hx).1,(nontrivial_two hy).1,(nontrivial_two hx).2,
    same_valuation hx hy he,mod_four_up_to_sign hx hy he⟩

end ReciprocalSums.CMCharacters
