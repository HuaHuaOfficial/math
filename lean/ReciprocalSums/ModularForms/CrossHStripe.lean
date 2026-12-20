import ReciprocalSums.ModularForms.CrossHCharge

/-! Taking an exact stripe of the paid family without changing the phase or the strict place. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
namespace Radial
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.CrossPrime.Triad.OddBound
open ReciprocalSums.Selmer (Γ Quad resGal)
open ReciprocalSums.ResidualRepresentations (outside)
open ReciprocalSums.EllipticCurves.Tower (Loc)
open Filter ReciprocalSums.DescentCohomology.First ReciprocalSums.DescentCohomology.Repair IntermediateField
open ReciprocalSums.Frobenius (AA)
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank
local notation "O" => ℤ_[2]
open ReciprocalSums.DescentCohomology.Radial (stripe)
variable {n a k r e d:ℕ} {S:Finset ℕ} {p:ArithmeticFiber n} {Q:Lens p}
    {K:IntermediateField ℚ AA} {α β:K} {F:K→+*ℚ_[2]}
    {ρ:Γ K→*K.fixingSubgroup} {s v:Γ K→ℕ} {ι:Type} {B:Set (Γ K)}

theorem Strict.cut_down {X:Tape α β (Q.raised k)}
    (hx:Strict α β s v B F (Q.raised k) e X)
    (he:(2:ℕ)^a • X=0):Strict α β s v B F (Q.raised k) a X:=by
  refine ⟨fun g x=>?_,hx.continuousAt,hx.outside,hx.strict,hx.rule⟩
  rw [←AddMonoidHom.nsmul_apply,←Pi.smul_apply,he]
  rfl

def budget (Q:Lens p) (k:ℕ) (S:Finset ℕ) (α β:K) (t d:ℕ):ℕ:=
  d+fixed_loss Q k S α β t+1

theorem strict_stripe [Fintype ι] (hα:α≠0) (hm:β≠0) (hl:α≠β) (hk:0<k)
    (ht:Finite (ScalarKer ρ r S F))
    (hc:Nat.card (ScalarKer ρ r S F)≤2^((S.card+1)*2))
    {X:ι→Tape α β (Q.raised k)} (hi:Function.Injective X)
    (hx:∀i,Strict α β s v (outside ρ r S) F (Q.raised k) (e+1) (X i))
    (t:ℕ)
    (hcard:2^(e*d+budget Q k S α β t d)≤Fintype.card ι):
    ∃b:ℕ,b≤e ∧ ∃z:Fin (2^d+1)→ι,
      Function.Injective (fun j=>(2:ℕ)^t • ((2:ℕ)^b • (X (z j)-X (z 0)))) ∧
      ∀j,Strict α β s v (outside ρ r S) F (Q.raised k) (t+1)
        ((2:ℕ)^b • (X (z j)-X (z 0))):=by
  let P:=Set.range (fun i=>(2:ℕ)^t • X i)
  letI:=Fintype.ofFinite P
  let q:ι→P:=fun i=>⟨_,i,rfl⟩
  have hq:=charged_family (a:=t) hα hm hl hk ht hc hi hx q
    (fun i j hij=>congrArg Subtype.val hij)
  have hbig:2^((e+1)*d)<Fintype.card P:=by
    by_contra! h
    have h₁:=hcard.trans (hq.trans (Nat.mul_le_mul_right _ h))
    rw [←pow_add] at h₁
    unfold budget at h₁
    exact (not_le_of_gt (Nat.pow_lt_pow_right (show 1<(2:ℕ) by decide)
      (show (e+1)*d+fixed_loss Q k S α β t<e*d+(d+fixed_loss Q k S α β t+1) by
        rw [Nat.succ_mul];omega))) h₁
  choose w hw using fun l:P=>l.property
  change ∀l:P,(2:ℕ)^t • X (w l)=l.val at hw
  have hP (x:P):(2:ℕ)^(e+1) • x.val=0:=by
    rw [←hw x,smul_comm]
    have hcap:(2:ℕ)^(e+1) • X (w x)=0:=by
      funext g;apply AddMonoidHom.ext;intro y
      rw [Pi.smul_apply,AddMonoidHom.nsmul_apply,(hx (w x)).capped]
      rfl
    rw [hcap,smul_zero]
  obtain ⟨b,hb,z,hz,hz'⟩:=stripe (fun x:P=>x.val) Subtype.val_injective
    (fun i j=>by rw [smul_sub,hP,hP,sub_self]) hbig
  refine ⟨b,Nat.le_of_lt_succ hb,w ∘ z,?_,?_⟩
  · intro i j hij
    apply hz
    change (2:ℕ)^t • ((2:ℕ)^b • (X (w (z i))-X (w (z 0))))=
      (2:ℕ)^t • ((2:ℕ)^b • (X (w (z j))-X (w (z 0)))) at hij
    have hh (l:Fin (2^d+1)):
        (2:ℕ)^t • ((2:ℕ)^b • (X (w (z l))-X (w (z 0))))=
        (2:ℕ)^b • (z l).val-(2:ℕ)^b • (z 0).val:=by
      rw [smul_comm,smul_sub ((2:ℕ)^t),hw (z l),hw (z 0),smul_sub]
    rw [hh i,hh j] at hij
    simpa only [sub_add_cancel] using congrArg (· + (2:ℕ)^b • (z 0).val) hij
  intro j
  refine (((hx (w (z j))).difference (hx (w (z 0)))).times ((2:ℕ)^b)).cut_down ?_
  change (2:ℕ)^(t+1) • ((2:ℕ)^b • (X (w (z j))-X (w (z 0))))=0
  have h:=hz' j 0
  rw [←mul_smul,show (2:ℕ)^(t+1)*2^b=2^(b+1)*2^t by rw [←pow_add,←pow_add,show t+1+b=b+1+t by omega],
    mul_smul ((2:ℕ)^(b+1)),smul_sub ((2:ℕ)^t),hw (z j),hw (z 0)]
  exact h


end Radial
end ReciprocalSums.CrossPrime.Triad

end
