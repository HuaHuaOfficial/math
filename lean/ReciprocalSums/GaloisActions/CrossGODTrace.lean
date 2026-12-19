import ReciprocalSums.GaloisActions.CrossGODDeck
import ReciprocalSums.Cohomology.CrossMTwisted

/-! Average only the genuine odd orbit of one address, before taking any
p-adic local valuation. No upper bound on its odd size is required. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
namespace ReciprocalSums.CrossPrime.Triad.Braid.OddDeck
open ReciprocalSums.Selmer (Γ Quad)
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center
open ReciprocalSums.DescentCohomology.Braid (Motion)
open ReciprocalSums.DescentCohomology.Braid.OddDeck (odd_back odd_split odd_null)
open ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.Frobenius Filter
open ReciprocalSums.TateModule (Axes)
open scoped Classical Topology
variable {I:Type} [AddCommGroup I] {χ:Quad ℚ} {α β:ℚ} {b:Γ ℚ→I}
    {e:ℕ} {P Q:I→Geom α β} {z:Γ ℚ→I→Geom α β}
    {U:Axes (Geom α β)} {τ:Γ ℚ}

private theorem aadd {A:Type} [AddCommGroup A] (k:ℕ) (x y:A) :
    k • (x+y)=k • x + k • y := smul_add k x y
private theorem asub {A:Type} [AddCommGroup A] (k:ℕ) (x y:A) :
    k • (x-y)=k • x - k • y := smul_sub k x y
private theorem acomm {A:Type} [AddCommGroup A] (k l:ℕ) (x:A) :
    k • (l • x)=l • (k • x) := smul_comm k l x
private theorem anull {A:Type} [AddCommGroup A] (k:ℕ) : k • (0:A)=0 := by simp
private theorem asum {A T : Type} [AddCommGroup A] [Fintype T] (k:ℕ) (f:T→A) :
    k • (∑t, f t) = ∑t,k • f t := by rw [Finset.smul_sum]

theorem sum_ab {T:Type} [Fintype T] (Y:T→Geom α β)
    (h:∀i,AbelianAt χ (Y i)) : AbelianAt χ (∑i,Y i) := by
  intro g hg
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _=>h i g hg

theorem restore (d:Base α β U χ τ) (hz:TwistedDescent χ b e P Q z)
    (j:I) (r:ℕ) {A:Geom α β} (ha:AbelianAt χ A) (g:cutGroup χ)
    (hg:b g.val=0) (hf:move α β g (r • P j+(2:ℕ)^e • A)=r • P j+(2:ℕ)^e • A) :
    let D:=(4:ℕ) • (r • Q j+A)
    move α β g D-D=r • z g.val j := by
  obtain ⟨B,hB,hc⟩:=hz.admits g j
  rw [hz.formula g j B hB hc,hg,add_zero]
  rw [hg,add_zero] at hc
  have hzero : (4:ℕ) • (move α β g A-A+r • B)=0 := by
    apply d.torsion_exponent (n:=e) _ (((ha.transport g).sub ha).add (hB.nsmul r))
    rw [aadd,asub,←map_nsmul,acomm ((2:ℕ)^e) r,hc,asub]
    rw [map_add,map_nsmul] at hf
    have h₀:=sub_eq_zero.mpr hf
    rw [← h₀]
    abel
  dsimp only
  rw [map_nsmul,map_add,map_nsmul,←asub,acomm r (4:ℕ),asub r,asub r]
  calc
    _ = (4:ℕ) • (r • move α β g (Q j)-r • Q j-r • B) +
        (4:ℕ) • (move α β g A-A+r • B) := by rw [←aadd];congr 1;abel
    _ = _ := by rw [hzero,add_zero]


theorem faithful {j:I} (hb:Motion (cutGroup χ) b)
    {J B:Type} [CommGroup J] [Fintype J] [CommGroup B]
    (φ:cutGroup χ→*J) (u:J→*B) (ht:Odd (Nat.card u.ker))
    (hf:∀g, φ g=1 ↔ b g.val=0 ∧ move α β g (P j)=P j) (g:cutGroup χ)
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

theorem average (d:Base α β U χ τ) (hb:Motion (cutGroup χ) b)
    (hz:TwistedDescent χ b e P Q z) (j:I) :
    ∃(B:Type) (_:CommGroup B) (_:Finite B) (h r:ℕ) (π:cutGroup χ→*B) (D:Geom α β),
      Nat.card B=2^h ∧ Odd r ∧
      (∀g:cutGroup χ,b g.val=0 → (∃n:ℕ,Odd n ∧ move α β (g^n) (P j)=P j) → π g=1) ∧
      (∀g:cutGroup χ,π g=1 → move α β g ((2:ℕ)^e • D)=(2:ℕ)^e • D ∧ move α β g D-D=r • z g.val j) := by
  obtain ⟨J,hJ,fJ,φ,hs,hf⟩:=orbit hb (hz.abelian j)
  obtain ⟨B,hB,fB,h,u,hcard,ht⟩:=odd_split (J:=J)
  let T:=u.ker
  let π:=u.comp φ
  let r:=Fintype.card T
  have hr:Odd r:=by unfold r;rw [←Nat.card_eq_fintype_card];exact ht
  have hkill (g:cutGroup χ) (hg:π g=1) : b g.val=0 := faithful (P:=P) (j:=j) hb φ u ht hf g hg
  choose pick hpick using fun t:T=>hs t.val
  have hpick' (t:T) : b (pick t).val=0:=hkill _ <| by
    rw [MonoidHom.comp_apply,hpick]
    exact t.property
  have hdiv (t:T) : ∃A,AbelianAt χ A ∧ (2:ℕ)^e • A=move α β (pick t) (P j)-P j:=by
    have H:=hz.admits (pick t) j
    rwa [hpick',add_zero] at H
  choose A hA hdivA using hdiv
  have hsum : r • P j+(2:ℕ)^e • ∑t,A t=∑t,move α β (pick t) (P j):=by
    rw [asum]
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
    have hfix : move α β g (r • P j+(2:ℕ)^e • ∑t,A t)=r • P j+(2:ℕ)^e • ∑t,A t:=by
      rw [hsum,map_sum]
      apply Fintype.sum_equiv (Equiv.mulLeft w)
      intro t
      change move α β g (move α β (pick t) (P j))=move α β (pick (w*t)) (P j)
      have heq:φ ((pick (w*t))⁻¹*(g*pick t))=1:=by
        rw [map_mul,map_inv,map_mul,hpick,hpick]
        exact inv_mul_cancel (φ g*t.val)
      have hh:=((hf _).mp heq).2
      rw [←move_mul]
      calc
        _=move α β (pick (w*t)) (move α β ((pick (w*t))⁻¹*(g*pick t)) (P j)) := by
          rw [←move_mul,mul_inv_cancel_left]
        _=_ := by rw [hh]
    have hres : move α β g D-D=r • z g.val j:=restore d hz j r (sum_ab A hA) g (hkill g hg) hfix
    refine ⟨?_,hres⟩
    rw [map_nsmul,←sub_eq_zero,←asub,hres,acomm ((2:ℕ)^e) r,
      hz.thread.apt g.val g.property j,anull]

end ReciprocalSums.CrossPrime.Triad.Braid.OddDeck
end
