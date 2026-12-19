import ReciprocalSums.HeckeOperators.OddDeck
import ReciprocalSums.LocalEstimates.Twisted

/-! Average only the genuine odd orbit of one address, before taking any
p-adic local valuation. No upper bound on its odd size is required. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
namespace ReciprocalSums.DescentCohomology.Braid.OddDeck
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Derivative
open ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.TateModule ReciprocalSums.Frobenius Filter
open scoped Classical Topology
variable {I:Type} [AddCommGroup I] {χ:Quad ℚ} {m:ℚ} {b:Γ ℚ→I}
    {e:ℕ} {P Q:I→Geom m} {z:Γ ℚ→I→Geom m}
    {U:Axes (Geom m)} {τ:Γ ℚ}

theorem sum_ab {T:Type} [Fintype T] (Y:T→Geom m)
    (h:∀i,AbelianAt χ (Y i)) : AbelianAt χ (∑i,Y i) := by
  intro g hg
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _=>h i g hg

theorem restore (d:Base m U χ τ) (hz:TwistedDescent χ b e P Q z)
    (j:I) (r:ℕ) {A:Geom m} (ha:AbelianAt χ A) (g:cutGroup χ)
    (hg:b g.val=0) (hf:move m g (r • P j+(2:ℕ)^e • A)=r • P j+(2:ℕ)^e • A) :
    let D:=(4:ℕ) • (r • Q j+A)
    move m g D-D=r • z g.val j := by
  obtain ⟨B,hB,hc⟩:=hz.admits g j
  rw [hz.formula g j B hB hc,hg,add_zero]
  rw [hg,add_zero] at hc
  have hzero : (4:ℕ) • (move m g A-A+r • B)=0 := by
    apply d.torsion_exponent (n:=e) _ (((ha.transport g).sub ha).add (hB.nsmul r))
    rw [smul_add,smul_sub,←map_nsmul,smul_comm ((2:ℕ)^e) r,hc,smul_sub]
    rw [map_add,map_nsmul] at hf
    have h₀:=sub_eq_zero.mpr hf
    rw [← h₀]
    abel
  dsimp only
  rw [map_nsmul,map_add,map_nsmul,←smul_sub,smul_comm r (4:ℕ),smul_sub r,smul_sub r]
  calc
    _ = (4:ℕ) • (r • move m g (Q j)-r • Q j-r • B) +
        (4:ℕ) • (move m g A-A+r • B) := by rw [←smul_add];congr 1;abel
    _ = _ := by rw [hzero,add_zero]


theorem faithful {j:I} (hb:Motion (cutGroup χ) b)
    {J B:Type} [CommGroup J] [Fintype J] [CommGroup B]
    (φ:cutGroup χ→*J) (u:J→*B) (ht:Odd (Nat.card u.ker))
    (hf:∀g, φ g=1 ↔ b g.val=0 ∧ move m g (P j)=P j) (g:cutGroup χ)
    (hg:u (φ g)=1) : b g.val=0 := by
  let t:u.ker:=⟨φ g,hg⟩
  have hpow : φ (g ^ Nat.card u.ker)=1:=by
    rw [map_pow]
    have hh:=congrArg (fun y:u.ker=>y.val) (show t ^ Nat.card u.ker=1 from pow_card_eq_one')
    exact hh
  have hbz:=((hf _).mp hpow).1
  rw [Subgroup.coe_pow,hb.pow g.property] at hbz
  obtain ⟨k,hk⟩:=hb.stop
  have H:=odd_back ht _ (hk (b g.val))
  rw [hbz,smul_zero] at H
  exact H.symm

theorem average (d:Base m U χ τ) (hb:Motion (cutGroup χ) b)
    (hz:TwistedDescent χ b e P Q z) (j:I) :
    ∃(B:Type) (_:CommGroup B) (_:Finite B) (h r:ℕ) (π:cutGroup χ→*B) (D:Geom m),
      Nat.card B=2^h ∧ Odd r ∧
      (∀g:cutGroup χ,b g.val=0 → (∃n:ℕ,Odd n ∧ move m (g^n) (P j)=P j) → π g=1) ∧
      (∀g:cutGroup χ,π g=1 → move m g ((2:ℕ)^e • D)=(2:ℕ)^e • D ∧ move m g D-D=r • z g.val j) := by
  obtain ⟨J,hJ,fJ,φ,hs,hf⟩:=orbit hb (hz.abelian j)
  obtain ⟨B,hB,fB,h,u,hcard,ht⟩:=odd_split (J:=J)
  let T:=u.ker
  let π:=u.comp φ
  let r:=Fintype.card T
  have hr:Odd r:=by unfold r;rw [←Nat.card_eq_fintype_card];exact ht
  have hkill (g:cutGroup χ) (hg:π g=1) : b g.val=0 := faithful (P:=P) (j:=j) hb φ u ht hf g hg
  choose α hα using fun t:T=>hs t.val
  have hα' (t:T) : b (α t).val=0:=hkill _ <| by
    rw [MonoidHom.comp_apply,hα]
    exact t.property
  have hdiv (t:T) : ∃A,AbelianAt χ A ∧ (2:ℕ)^e • A=move m (α t) (P j)-P j:=by
    have H:=hz.admits (α t) j
    rwa [hα',add_zero] at H
  choose A hA hdivA using hdiv
  have hsum : r • P j+(2:ℕ)^e • ∑t,A t=∑t,move m (α t) (P j):=by
    rw [Finset.smul_sum]
    simp only [hdivA,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ]
    unfold r
    abel
  let D:=(4:ℕ) • (r • Q j+∑t,A t)
  refine ⟨B,hB,fB,h,r,π,D,hcard,hr,?_,?_⟩
  · rintro g hg ⟨n,hn,hn'⟩
    apply odd_null hcard hn
    rw [←map_pow,MonoidHom.comp_apply,(hf _).mpr ⟨by rw [Subgroup.coe_pow,hb.pow g.property,hg,smul_zero],hn'⟩,map_one]
  · intro g hg
    let w:T:=⟨φ g,hg⟩
    have hfix : move m g (r • P j+(2:ℕ)^e • ∑t,A t)=r • P j+(2:ℕ)^e • ∑t,A t:=by
      rw [hsum,map_sum]
      apply Fintype.sum_equiv (Equiv.mulLeft w)
      intro t
      change move m g (move m (α t) (P j))=move m (α (w*t)) (P j)
      have heq:φ ((α (w*t))⁻¹*(g*α t))=1:=by
        rw [map_mul,map_inv,map_mul,hα,hα]
        exact inv_mul_cancel (φ g*t.val)
      have hh:=((hf _).mp heq).2
      rw [←move_mul]
      calc
        _=move m (α (w*t)) (move m ((α (w*t))⁻¹*(g*α t)) (P j)) := by
          rw [←move_mul,mul_inv_cancel_left]
        _=_ := by rw [hh]
    have hres : move m g D-D=r • z g.val j:=restore d hz j r (sum_ab A hA) g (hkill g hg) hfix
    refine ⟨?_,hres⟩
    rw [map_nsmul,←sub_eq_zero,←smul_sub,hres,smul_comm ((2:ℕ)^e) r,
      hz.thread.apt g.val g.property j,smul_zero]

end ReciprocalSums.DescentCohomology.Braid.OddDeck
end
