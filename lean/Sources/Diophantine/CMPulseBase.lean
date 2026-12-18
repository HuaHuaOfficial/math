import DotsCMPulseRatioAll

/-! CP984–990. Fix one true unit above each old ideal at *all* heights.
No counting over unrelated choices of finite lifts. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair.Pulse
open Tate Return AstraSelmer G5.AstraFrob
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical

theorem residue_compact (n:ℕ) (v:M n) :
    IsCompact {x:ℤ_[2] | red n x=v}:=by
  obtain ⟨y,rfl⟩:=red_onto n v
  have eq:{x:ℤ_[2] | red n x=red n y}=Set.range (fun t:ℤ_[2]=>y+2^n*t):=by
    ext x
    change red n x=red n y ↔ ∃t:ℤ_[2],y+2^n*t=x
    rw [←sub_eq_zero,←map_sub,red_zero]
    change (∃t:ℤ_[2],x-y=2^n*t) ↔ _
    apply exists_congr
    intro t
    constructor <;> intro ht <;> linear_combination -ht
  rw [eq]
  exact isCompact_range (by fun_prop)

theorem common_lift : Function.Surjective log4:=by
  intro y
  let E:=fun n:ℕ=>{x:ℤ_[2] | ∃ w:ℤ_[2]ˣ,w.val=x ∧ red n (log4 w)=red n y}
  have hn (n:ℕ):(E n).Nonempty:=by
    obtain ⟨u,hu⟩:=digit_onto n (red n y)
    refine ⟨(Tate.lift u).val,Tate.lift u,rfl,?_⟩
    rwa [←digit_red,Tate.lift_spec]
  have hc (n:ℕ):IsCompact (E n):=by
    obtain ⟨u,hu⟩:=digit_onto n (red n y)
    have eq:E n={x:ℤ_[2] | red (n+2) x=u.val} ∪
        {x:ℤ_[2] | red (n+2) x=(-u).val}:=by
      ext x
      change (∃w:ℤ_[2]ˣ,w.val=x ∧ red n (log4 w)=red n y) ↔
        red (n+2) x=u.val ∨ red (n+2) x=(-u).val
      constructor
      · rintro ⟨w,rfl,hw⟩
        rw [←digit_red,←hu,digit_fibre] at hw
        exact hw.imp (fun h=>congrArg Units.val h) (fun h=>congrArg Units.val h)
      · intro h
        have hx:IsUnit x:=unit_at_top (n:=n+2) (by omega) (by
          rcases h with h|h
          · rw [h];exact u.isUnit
          · rw [h];exact (-u).isUnit)
        refine ⟨hx.unit,rfl,?_⟩
        rw [←digit_red,←hu,digit_fibre]
        exact h.imp (fun e=>Units.ext e) (fun e=>Units.ext e)
    rw [eq]
    exact (residue_compact _ _).union (residue_compact _ _)
  have hd (n:ℕ):E (n+1)⊆E n:=by
    rintro x ⟨w,rfl,he⟩
    refine ⟨w,rfl,?_⟩
    rw [←red_compat (Nat.le_succ n) (log4 w),he,red_compat (Nat.le_succ n)]
  obtain ⟨x,hx⟩:=IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    E hd hn (hc 0) (fun n=>(hc n).isClosed)
  obtain ⟨w,hw,_⟩:=Set.mem_iInter.mp hx 0
  refine ⟨w,?_⟩
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  obtain ⟨v,hv,h⟩:=Set.mem_iInter.mp hx n
  rw [show w=v from Units.ext (hw.trans hv.symm)]
  exact h

variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)] {n:ℕ}
    {a:ClassGroup A→ℤ_[2]} {x:ClassGroup A→ℤ_[2]ˣ} {W:Type*} [AddCommMonoid W]

def sectionAt (n:ℕ) (x:ClassGroup A→ℤ_[2]ˣ) (i:ClassGroup A) : Disk A n :=
  (i,redU (n+2) (x i))

theorem pair_at (h:∀i,log4 (x i)=a i) (i:ClassGroup A) (F:U n→W) :
    (∑v:U n,if coord a (i,v)=0 then F v else 0)=
      F (redU (n+2) (x i))+F (redU (n+2) (-(x i))):=by
  let u:=redU (n+2) (x i)
  have hu: -u=redU (n+2) (-(x i)):=by
    apply Units.ext
    exact (map_neg (red (n+2)) (x i).val).symm
  rw [←hu]
  have e (v:U n):coord a (i,v)=0 ↔ v=u ∨ v= -u:=by
    change red n (a i)-Dyadic.digit n v=0 ↔ _
    rw [sub_eq_zero,eq_comm,←h,←digit_red,digit_fibre]
  have e' (v:U n) :
      (if coord a (i,v)=0 then F v else 0)=
        (if v=u then F v else 0)+(if v= -u then F v else 0):=by
    simp only [e]
    by_cases hv:v=u
    · subst v;simp [no_sign_fixed]
    simp [hv]
  simp_rw [e']
  rw [Finset.sum_add_distrib]
  simp [u]

theorem pair_disk (h:∀i,log4 (x i)=a i) (F:Disk A n→W) :
    (∑d:Disk A n,if coord a d=0 then F d else 0)=
      ∑i:ClassGroup A,(F (sectionAt n x i)+F (sectionAt n (-x) i)):=by
  unfold Disk
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _=>pair_at h i (fun v=>F (i,v))

theorem pair_split {J:Type} [Fintype J] (h:∀i,log4 (x i)=a i) (F:Disk A n×J→W) :
    (∑d:Disk A n×J,if coord a d.1=0 then F d else 0)=
      ∑i:ClassGroup A,∑j:J,(F (sectionAt n x i,j)+F (sectionAt n (-x) i,j)):=by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _=>pair_disk h (fun d=>F (d,j))

#print axioms residue_compact
#print axioms common_lift
#print axioms pair_at
#print axioms pair_disk
#print axioms pair_split
end DotsCurve.Center.Receiver.CM.AxisPair.Pulse
end