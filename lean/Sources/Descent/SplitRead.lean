import ReceiverSplitAxes
import ReceiverSplitLift

/-! RR37b. On one fixed finite old disk choose the basis before the
auxiliary prime. Each horizontal branch is actually read from the
old algebraic table, and the other r-1 terms descend as *one trace*.
No assertion that every individual new term is algebraic is needed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace DotsCurve.Center.Receiver.CM.AxisPair
open Tate Velu UpperHalfPlane Return Return.Landing QSeries QSeries.Wheel
open AstraSelmer G5.AstraFrob DotsCurve.Good DotsCurve.TateImage AstraQuadraticOrder
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors

variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] {p N n q r:ℕ} [NeZero N] [Fact p.Prime] {f:Form p N}
    {o:Oriented A f} {π:A→+*ZMod N} {S:DyadicAt p π}
    {R:Reps A N q} {m:ℚ} {M:Model} {V:ℂ→+Points (m:ℂ)} {c:ℂ} {b:ℕ→ℤ}
    {ιc:AA→+*ℂ} {D:Fibre S.e o n} {d:Disk A n}

structure OldBasis (D:Fibre S.e o n) (R:Reps A N q) (d:Disk A n) where
  y : A
  w : A
  z : ℍ
  unit : IsUnit (π y)
  ker : π w=0
  H : Runs (D.orbit (R.rep d.1).val d.2) y w
  nz : o.i w≠0
  link : o.i y=o.i w*(z:ℂ)

theorem simultaneous_axes (D:Fibre S.e o (n+1)) (R:Reps A N q) (ho:p%8=7) (hd:2∣N)
    (hfans:Fans π) : ∃ B:ℕ, ∃ G:∀ d:Disk A (n+1), OldBasis D R d,
      ∀ r:ℕ, ∀ [Fact r.Prime], B<r → ∀ d, ∀ φ:A→+*ZMod r, φ (G d).w≠0 := by
  have all (d:Disk A (n+1)) : Nonempty (OldBasis D R d) := by
    obtain ⟨y,v,hf⟩ := fits D (J:=R.rep d.1) ho hd (R.hN _) hfans d.2
    let z:ℍ := ⟨_,upper hf.pos⟩
    exact ⟨⟨y,2*v,z,hf.unit,by rw [map_mul,hf.ker,mul_zero],hf.H,det_ne hf.pos,
      (mul_div_cancel₀ _ (det_ne hf.pos)).symm⟩⟩
  let G := fun d => Classical.choice (all d)
  have h (d:Disk A (n+1)) : (G d).w≠0 := by
    intro he
    exact (G d).nz (by rw [he,map_zero])
  choose B hB using (fun d=>large_axis (h d))
  refine ⟨Finset.univ.sup B,G,?_⟩
  intro r hr hb d φ
  exact hB d r (lt_of_le_of_lt (Finset.le_sup (f:=B) (Finset.mem_univ d)) hb) φ

namespace OldBasis
variable (G:OldBasis D R d) {hN:1<N}

theorem old (hm:m≠0) (hl:m≠1) (ho:p%8=7) (hd:2∣N)
    (hp:Param M m hN b V c) (hs:Safe D N M) (ιc:AA→+*ℂ) :
    plain ιc m (read ιc M m (D.genuine π R d))=V (c*eichler m N b G.z) := by
  obtain ⟨hz,hj⟩ := G.H.marked_axes hN (R.hN _) G.unit G.ker G.nz G.link
  rw [D.clean_eq π (R.hN _)] at hj
  exact (read_at hm hl hp (all_genuine S ho hd D R ιc d) hj
    (hs ((R.hN _).smaller hd) hz)).2

variable [Fact r.Prime] {φ:A→+*ZMod r} {t:ℤ_[2]} {σ:Equiv.Perm (Disk A n)}

def idx (φ:A→+*ZMod r) : Option (Fin r) := some (branchIndex φ G.y G.w)

theorem horizontal (hm:m≠0) (hl:m≠1) (ho:p%8=7) (hd:2∣N)
    (hp:Param M m hN b V c) (hs:Safe D N M) (ιc:AA→+*ℂ)
    (hc:r.Coprime N) (hφ:φ G.w≠0) (hσ:D.Translates π R (RingHom.ker φ) t σ) :
    plain ιc m (read ιc M m (D.genuine π R (σ d))) =
      V (c*eichler m N b (newZ r G.z (G.idx φ))) := by
  obtain ⟨hz,hj⟩ := G.H.at_child hN (R.hN _) G.unit G.ker G.nz G.link φ hφ hc
  rw [←point_child hσ hd hc] at hj
  exact (read_at hm hl hp (all_genuine S ho hd D R ιc (σ d)) hj
    (hs (Clean.smaller ((prime_clean φ hc).mul_left (R.hN d.1)) hd) hz)).2

theorem two_shapes (hd:2∣N) (ho:p%8=7) (hc:r.Coprime N) (hφ:φ G.w≠0)
    (hσ:D.Translates π R (RingHom.ker φ) t σ)
    {ρ:ℂ→+*ℂ_[2]} (hρ:∀a,ρ (o.i a)=incl (S.e a)) :
    let z' := newZ r G.z (G.idx φ)
    ok r z' ∧ Shape o (D.orbit (R.rep (σ d).1).val (σ d).2) z' ∧
      Shape o (D.orbit (R.rep d.1).val d.2) (tile r none z') := by
  have hN : 1<N := Nat.le_of_dvd (NeZero.pos N) hd
  have H := G.H.at_child hN (R.hN _) G.unit G.ker G.nz G.link φ hφ hc
  have h₀ := child_shape hσ hd hc d H.1
  have h₁ := G.H.far_parent G.nz G.link (branchIndex φ G.y G.w)
  have hs {I:Ideal A} {u:U n} {z:ℍ} (hi:Clean I N) (hz:Shape o (D.orbit I u) z) :
      ModularForm.E₄ z≠0 := by
    intro he
    have hu := Shape.read_unit D R hρ ho hd (hi.smaller hd) hz
    simp [chartFn,he] at hu
  exact ⟨⟨hs (R.hN _) h₀,hs (R.hN _) h₁⟩,h₀,h₁⟩


def live (P:Split A r) := (Finset.univ.erase (G.idx P.l)).erase (G.idx P.r)

theorem count_live (P:Split A r) (hl:P.l G.w≠0) (hr:P.r G.w≠0) (h₂:2<r) :
    (G.live P).card=r-1 := by
  have hne : G.idx P.r ≠ G.idx P.l := fun h => G.H.two_axes P hl hr h₂ (Option.some.inj h.symm)
  rw [live,Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_option,
      Fintype.card_fin,Nat.add_sub_cancel]

theorem vertical_trace (hm:m≠0) (hl:m≠1) (ho:p%8=7) (hd:2∣N)
    (hp:Param M m hN b V c) (hs:Safe D N M) (ιc:AA→+*ℂ) (hb:Allow N b)
    (P:Split A r) (hc:r.Coprime N) (h₂:2<r) (hL:P.l G.w≠0) (hR:P.r G.w≠0)
    {τ:Equiv.Perm (Disk A n)} (hσ:D.Translates π R (RingHom.ker P.l) t σ)
    (hτ:D.Translates π R (RingHom.ker P.r) (-t) τ) :
    let Y := read ιc M m ∘ D.genuine π R
    plain ιc m (pointTrace m r • Y d - Y (σ d) - Y (τ d)) =
      ∑ i ∈ G.live P, V (c*eichler m N b (newZ r G.z i)) := by
  have hne : G.idx P.r ≠ G.idx P.l := fun h => G.H.two_axes P hL hR h₂ (Option.some.inj h.symm)
  have hn : ¬r∣N := (Nat.Prime.coprime_iff_not_dvd (Fact.out:r.Prime)).mp hc
  let E := fun i:Option (Fin r)=>V (c*eichler m N b (newZ r G.z i))
  have hsum : ∑ i, E i=pointTrace m r • V (c*eichler m N b G.z) :=
    hecke_image V c m hb hn G.z
  dsimp only [Function.comp_apply]
  rw [map_sub,map_sub,map_zsmul,G.old hm hl ho hd hp hs ιc,
    G.horizontal hm hl ho hd hp hs ιc hc hL hσ,G.horizontal hm hl ho hd hp hs ιc hc hR hτ]
  change pointTrace m r • V (c*eichler m N b G.z)- E (G.idx P.l) - E (G.idx P.r)
    = ∑ i ∈ G.live P, E i
  rw [←hsum,←Finset.sum_erase_add _ E (Finset.mem_univ (G.idx P.l)),add_sub_cancel_right,
    ←Finset.sum_erase_add _ E (Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩),add_sub_cancel_right]
  rfl

end OldBasis
#print axioms simultaneous_axes
#print axioms OldBasis.horizontal
#print axioms OldBasis.two_shapes
#print axioms OldBasis.count_live
#print axioms OldBasis.vertical_trace
end DotsCurve.Center.Receiver.CM.AxisPair
