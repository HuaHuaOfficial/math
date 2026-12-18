import DotsCrossGClock
import DotsWeilAct

/-! Integral Tate matrices on the actual three-root torsion, over
an arbitrary characteristic-zero base field. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace DotsLift.CrossPrime.Triad.FixedOdd
open G5.AstraTate G5.AstraShear Matrix OddBound
open AstraSelmer (Γ Ω ι)
open scoped Classical
variable {K:Type} [Field K] [CharZero K] {α β:K}
variable (U:Axes (Geom α β))
local notation "O" => ℤ_[2]

def fullAction (α β:K) : Γ K→*AddMonoid.End (Geom α β) where
  toFun:=G5.CTSk.actHom (stable α β)
  map_one':=AddMonoidHom.ext fun x=>by cases x <;> rfl
  map_mul' g h:=AddMonoidHom.ext fun x=>G5.CTSk.act_mul (h:=stable α β) g h x

abbrev rho : Γ K→*Mat:=matrix U (fullAction α β)

private theorem stageInt (e:ℕ) (a b:O) :
    ∃i j:ℤ,digits e a=i ∧ digits e b=j:=by
  exact ⟨(digits e a).val,(digits e b).val,by simp,by simp⟩

private theorem stage_exists (e:ℕ) (a b:O) :
    ∃x:Vect α β e,∀i j:ℤ,digits e a=i→digits e b=j→combine U e i j=x.val:=by
  obtain ⟨i,j,hi,hj⟩:=stageInt e a b
  refine ⟨⟨combine U e i j,?_⟩,?_⟩
  · change (2:ℕ)^e • combine U e i j=0
    rw [←Nat.cast_smul_eq_nsmul ℤ]
    push_cast
    unfold combine
    rw [smul_add,smul_comm ((2:ℤ)^e) i,smul_comm ((2:ℤ)^e) j,
       kill,kill,smul_zero,smul_zero,zero_add]
  intro r s hr hs
  apply (coordinates_iff U e).mpr
  have h₁:=(ZMod.intCast_eq_intCast_iff_dvd_sub i r (2^e)).mp (hi.symm.trans hr)
  have h₂:=(ZMod.intCast_eq_intCast_iff_dvd_sub j s (2^e)).mp (hj.symm.trans hs)
  simpa using And.intro h₁ h₂

def stage (e:ℕ) (a b:O) : Vect α β e:=(stage_exists U e a b).choose

theorem stage_eq (e:ℕ) {a b:O} (i j:ℤ) (hi:digits e a=i) (hj:digits e b=j):
    (stage U e a b).val=combine U e i j:=((stage_exists U e a b).choose_spec i j hi hj).symm

theorem stage_rep {a b:O} {x:ℕ→Geom α β} (h:Rep U x a b) (e:ℕ):
    (stage U e a b).val=x e:=by
  obtain ⟨i,j,hi,hj,hx⟩:=h e
  exact (stage_eq U e i j hi hj).trans hx

theorem stage_onto (e:ℕ) (x:Vect α β e) : ∃a b:O,stage U e a b=x:=by
  have he:((2:ℤ)^e) • x.val=0:=by
    rw [show (2:ℤ)^e=↑((2:ℕ)^e) by simp,Nat.cast_smul_eq_nsmul]
    exact x.property
  obtain ⟨i,j,h⟩:=coordinates U e he
  exact ⟨i,j,Subtype.ext ((stage_eq U e i j (map_intCast (digits e) i)
    (map_intCast (digits e) j)).trans h)⟩

theorem stage_iff (e:ℕ) {a b c d:O} :
    stage U e a b=stage U e c d ↔ digits e a=digits e c ∧ digits e b=digits e d:=by
  obtain ⟨i,j,hi,hj⟩:=stageInt e a b
  obtain ⟨r,s,hr,hs⟩:=stageInt e c d
  rw [Subtype.ext_iff,stage_eq U e i j hi hj,stage_eq U e r s hr hs,
    coordinates_iff,hi,hj,hr,hs,@eq_comm _ (i:ZMod (2^e)) (r:ZMod (2^e)),
    @eq_comm _ (j:ZMod (2^e)) (s:ZMod (2^e)),ZMod.intCast_eq_intCast_iff_dvd_sub,
    ZMod.intCast_eq_intCast_iff_dvd_sub]
  simp

theorem stage_add (e:ℕ) (a b c d:O) :
    stage U e (a+c) (b+d)=stage U e a b+stage U e c d:=by
  obtain ⟨i,j,hi,hj⟩:=stageInt e a b
  obtain ⟨r,s,hr,hs⟩:=stageInt e c d
  have ha:digits e (a+c)=↑(i+r):=by rw [map_add,hi,hr,Int.cast_add]
  have hb:digits e (b+d)=↑(j+s):=by rw [map_add,hj,hs,Int.cast_add]
  apply Subtype.ext
  change _=(stage U e a b).val+(stage U e c d).val
  rw [stage_eq U e _ _ ha hb,stage_eq U e _ _ hi hj,stage_eq U e _ _ hr hs,combine_add]

theorem stage_act (e:ℕ) (g:Γ K) (a b:O) :
    vectors α β e g (stage U e a b)=
      stage U e (rho U g 0 0*a+rho U g 0 1*b) (rho U g 1 0*a+rho U g 1 1*b):=by
  have h:Rep U (fun i=>(stage U i a b).val) a b:=by
    intro i
    obtain ⟨u,v,hu,hv⟩:=stageInt i a b
    exact ⟨u,v,hu,hv,(stage_eq U i u v hu hv).symm⟩
  exact Subtype.ext (stage_rep U (rep_map U (matrix_spec U (fullAction α β) g) h) e).symm

theorem stage_endo (e:ℕ) (A:Mat) : ∃J:Vect α β e→+Vect α β e,∀a b:O,
    J (stage U e a b)=stage U e (A 0 0*a+A 0 1*b) (A 1 0*a+A 1 1*b):=by
  choose x y he using stage_onto U e
  let f (v:Vect α β e):=stage U e (A 0 0*x v+A 0 1*y v) (A 1 0*x v+A 1 1*y v)
  have hf (a b:O):f (stage U e a b)=
      stage U e (A 0 0*a+A 0 1*b) (A 1 0*a+A 1 1*b):=by
    obtain ⟨hx,hy⟩:=(stage_iff U e).mp (he (stage U e a b))
    apply (stage_iff U e).mpr
    simp only [map_add,map_mul,hx,hy,and_self]
  refine ⟨AddMonoidHom.mk' f ?_,hf⟩
  rintro u v
  obtain ⟨a,b,rfl⟩:=stage_onto U e u
  obtain ⟨c,d,rfl⟩:=stage_onto U e v
  rw [←stage_add,hf,hf,hf,←stage_add]
  congr 1 <;> ring

end DotsLift.CrossPrime.Triad.FixedOdd
#print axioms DotsLift.CrossPrime.Triad.FixedOdd.stage_onto
#print axioms DotsLift.CrossPrime.Triad.FixedOdd.stage_act
#print axioms DotsLift.CrossPrime.Triad.FixedOdd.stage_endo
end

/- Red 195 / DotsWeilDeterminant: static source joined before first elaboration. -/
/-! The actual Weil symbol determines the full integral determinant,
not just its square or its value modulo the residue characteristic. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace DotsLift.CrossPrime.Triad.FixedOdd
open G5.AstraTate G5.AstraShear Matrix OddBound
open AstraSelmer (Γ Ω ι)
open scoped Classical
variable {K:Type} [Field K] [CharZero K] {α β:K}
variable (U:Axes (Geom α β))
local notation "O" => ℤ_[2]

def column (A:G5.AstraTate.Tower (Geom α β)) (e:ℕ):Vect α β e:=
  ⟨A.point e,by
    change (2:ℕ)^e • A.point e=0
    rw [←Nat.cast_smul_eq_nsmul ℤ]
    simpa using kill A e⟩

theorem word (e:ℕ) (x:Vect α β e) :
    ∃a b:ℤ,a • column U.P e+b • column U.Q e=x:=by
  have hx:((2:ℤ)^e) • x.val=0:=by
    rw [show (2:ℤ)^e=↑((2:ℕ)^e) by simp,Nat.cast_smul_eq_nsmul]
    exact x.property
  obtain ⟨i,j,h⟩:=coordinates U e hx
  exact ⟨i,j,Subtype.ext h⟩

variable (hα:α≠0) (hm:β≠0) (hl:α≠β)
theorem symbol_primitive (e:ℕ) (u:ℤ)
    (hu:u • weil hα hm hl e (column U.P e) (column U.Q e)=0) :
    (u:ZMod (2^e))=0:=by
  let P:=column U.P e
  let Q:=column U.Q e
  have h₀:weil hα hm hl e P P=0:=congrArg Additive.ofMul (pairing_self hα hm hl e _)
  have h:u • P=0:=by
    apply weil_injective hα hm hl e
    rw [map_zsmul,map_zero]
    apply AddMonoidHom.ext
    intro x
    obtain ⟨a,b,rfl⟩:=word U e x
    change u • weil hα hm hl e P (a • P+b • Q)=0
    rw [map_add,map_zsmul,map_zsmul,h₀,smul_zero,zero_add,smul_comm u b,hu,smul_zero]
  have hk:combine U e u 0=0:=by
    rw [combine,zero_smul,add_zero]
    exact congrArg Subtype.val h
  have hd:=(kernel U e hk).1
  rw [← Int.cast_zero (R:=ZMod (2^e)),ZMod.intCast_eq_intCast_iff_dvd_sub]
  simpa using hd

private theorem det_scalar {V:Type} [AddCommGroup V] (a b c l:ℤ) (d:ℕ) (x:V)
    (h:a • (l • x)+b • (c • (-x))=d • x) : (a*l-c*b-(d:ℤ)) • x=0:=by
  have hneg (i:ℤ) (y:V) : i • (-y)= -(i • y):=by
    apply eq_neg_of_add_eq_zero_left
    rw [←smul_add,neg_add_cancel,smul_zero]
  rw [hneg,hneg] at h
  rw [sub_smul,sub_smul,mul_smul,mul_comm c b,mul_smul,natCast_zsmul,sub_eq_zero,
    sub_eq_add_neg]
  exact h

include hα hm hl in
theorem rho_det (g:Γ K) (d:ℕ)
    (hg:∀e:ℕ,∀z:Ω K,z^(2^e:ℕ)=1 → g z=z^d) : (rho U g).det=(d:O):=by
  apply PadicInt.ext_of_toZModPow.mp
  intro e
  let P:=column U.P e
  let Q:=column U.Q e
  let A:=rho U g
  obtain ⟨a,b,ha,hb,hx⟩:=(matrix_spec U (fullAction α β) g).1 e
  obtain ⟨c,l,hc,hl',hy⟩:=(matrix_spec U (fullAction α β) g).2 e
  have hp:vectors α β e g P=a • P+b • Q:=Subtype.ext hx.symm
  have hq:vectors α β e g Q=c • P+l • Q:=Subtype.ext hy.symm
  have hpp:weil hα hm hl e P P=0:=congrArg Additive.ofMul (pairing_self hα hm hl e _)
  have hqq:weil hα hm hl e Q Q=0:=congrArg Additive.ofMul (pairing_self hα hm hl e _)
  have hqp:weil hα hm hl e Q P= -weil hα hm hl e P Q:=congrArg Additive.ofMul (pairing_flip hα hm hl e _ _)
  have w:=weil_step hα hm hl g d (hg e) P Q
  rw [hp,hq,map_add (weil hα hm hl e),map_zsmul (weil hα hm hl e),map_zsmul (weil hα hm hl e)] at w
  change a • (weil hα hm hl e P (c • P+l • Q))+b • (weil hα hm hl e Q (c • P+l • Q))=
    d • (weil hα hm hl e P Q) at w
  rw [map_add,map_add,map_zsmul,map_zsmul,map_zsmul,map_zsmul,hpp,hqq,hqp,smul_zero,
    zero_add,smul_zero,add_zero] at w
  have hdet:=det_scalar a b c l d (weil hα hm hl e P Q) w
  have hu:=symbol_primitive U hα hm hl e _ hdet
  change digits e A.det=digits e (d:O)
  change digits e (A 0 0)=a at ha
  change digits e (A 1 0)=b at hb
  change digits e (A 0 1)=c at hc
  change digits e (A 1 1)=l at hl'
  rw [Matrix.det_fin_two,map_sub,map_mul,map_mul,ha,hb,hc,hl',map_natCast]
  push_cast at hu
  exact sub_eq_zero.mp hu

end DotsLift.CrossPrime.Triad.FixedOdd
#print axioms DotsLift.CrossPrime.Triad.FixedOdd.symbol_primitive
#print axioms DotsLift.CrossPrime.Triad.FixedOdd.rho_det
end

/- Red 196 / DotsWeilAct: static source joined before first elaboration. -/
/-! Descending integral matrix identities to actual endomorphisms of
the geometric coefficient group, including the full conductor cost. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace DotsLift.CrossPrime.Triad.FixedOdd
open G5.AstraTate G5.AstraShear Matrix OddBound
open AstraSelmer (Γ Ω ι)
open scoped Classical
variable {K:Type} [Field K] [CharZero K] {α β:K}
variable (U:Axes (Geom α β))
local notation "O" => ℤ_[2]

variable (e:ℕ)

def work (A:Mat) : AddMonoid.End (Vect α β e):=(stage_endo U e A).choose

theorem work_stage (A:Mat) (a b:O) :
    work U e A (stage U e a b)=stage U e (A 0 0*a+A 0 1*b) (A 1 0*a+A 1 1*b):=
  (stage_endo U e A).choose_spec a b

theorem work_equal {A B:AddMonoid.End (Vect α β e)}
    (h:∀a b:O,A (stage U e a b)=B (stage U e a b)) : A=B:=by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨a,b,rfl⟩:=stage_onto U e x
  exact h a b

def implement : Mat→+*AddMonoid.End (Vect α β e) where
  toFun:=work U e
  map_one':=by
    apply work_equal U e
    intro a b
    change _=stage U e a b
    rw [work_stage]
    simp [Matrix.one_apply]
  map_mul' A B:=by
    apply work_equal U e
    intro a b
    change _=work U e A (work U e B (stage U e a b))
    rw [work_stage,work_stage,work_stage]
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    congr 1 <;> ring
  map_zero':=by
    apply work_equal U e
    intro a b
    change _=0
    rw [work_stage]
    apply Subtype.ext
    simpa [combine] using stage_eq U e (a:=0) (b:=0) 0 0 (by simp) (by simp)
  map_add' A B:=by
    apply work_equal U e
    intro a b
    change _=work U e A (stage U e a b)+work U e B (stage U e a b)
    rw [work_stage,work_stage,work_stage,←stage_add]
    simp only [Matrix.add_apply]
    congr 1 <;> ring

theorem implement_rho (g:Γ K) : implement U e (rho U g)=vectors α β e g:=by
  apply work_equal U e
  intro a b
  exact (work_stage U e (rho U g) a b).trans (stage_act U e g a b).symm

theorem implement_payment (t:Γ K) (A J:Mat) (q:ℕ) (h:(rho U t-1)*J=q • A) :
    ∃j:Vect α β e→+Vect α β e,∀x:Vect α β e,
      vectors α β e t (j x)-j x=q • implement U e A x:=by
  have hs:=congrArg (implement U e) h
  rw [map_mul,map_sub,map_one,implement_rho,map_nsmul] at hs
  exact ⟨implement U e J,fun x=>DFunLike.congr_fun hs x⟩

theorem implement_bad (t f:Γ K) (r:ℤ) (J:Mat) (q:ℕ)
    (h:(rho U t-1)*J=q • (rho U f-r • (1:Mat))) :
    ∃j:Vect α β e→+Vect α β e,∀x:Vect α β e,
      vectors α β e t (j x)-j x=q • (vectors α β e f x-r • x):=by
  obtain ⟨j,hj⟩:=implement_payment U e t _ _ _ h
  rw [map_sub,map_zsmul,map_one,implement_rho] at hj
  exact ⟨j,hj⟩

end DotsLift.CrossPrime.Triad.FixedOdd
#print axioms DotsLift.CrossPrime.Triad.FixedOdd.implement_rho
#print axioms DotsLift.CrossPrime.Triad.FixedOdd.implement_payment
#print axioms DotsLift.CrossPrime.Triad.FixedOdd.implement_bad
end
