import ReciprocalSums.CurveModels.Finite
import ReciprocalSums.PrimeEstimates.PrimeJacobiSelection

/-! An auxiliary prime avoiding *every* non-backtracking
two-step edge between a prescribed finite set of classes. We work
entirely on integral matrices. No CM-field splitting theorem is
required: a positive binary determinant form supplies all characters. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
open UpperHalfPlane Matrix ReciprocalSums.Diophantine.FiveTerm
open scoped Classical MatrixGroups NumberTheorySymbols ComplexConjugate
abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

def Links (z w:ℍ) (M:Mat) : Prop :=
  (M 0 0:ℂ)*z+M 0 1=(w:ℂ)*((M 1 0:ℂ)*z+M 1 1)

def wedge (X Y:Mat) : ℤ := X 1 0*Y 1 1-X 1 1*Y 1 0
def cross (X Y:Mat) : ℤ := X 0 0*Y 1 1+X 1 1*Y 0 0-X 0 1*Y 1 0-X 1 0*Y 0 1
def disc (X Y:Mat) : ℤ := (cross X Y)^2-4*X.det*Y.det
variable {X Y Z:Mat} {z w u:ℍ}

theorem independent (z:ℍ) {a b:ℤ} (h:(a:ℂ)*z+b=0) : a=0 ∧ b=0 := by
  have hi := congrArg Complex.im h
  simp only [Complex.add_im,Complex.mul_im,Complex.intCast_im,Complex.intCast_re,
    Complex.zero_im,zero_mul,add_zero] at hi
  have ha : a=0 := by exact_mod_cast (mul_eq_zero.mp hi).resolve_right z.im_pos.ne'
  simp [ha] at h
  exact ⟨ha,h⟩

theorem Links.zero (h:Links z w X) (hl:X 1 0=0) (hr:X 1 1=0) : X=0 := by
  rw [Links,hl,hr,Int.cast_zero,zero_mul,add_zero,mul_zero] at h
  obtain ⟨ha,hb⟩ := independent z h
  ext i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact hl
  · exact hr

theorem Links.det_pos (h:Links z w X) (hne:X≠0) : 0<X.det := by
  have hn : ((X 1 0:ℂ)*z+X 1 1)≠0 := by
    intro h₀
    exact hne (h.zero (independent z h₀).1 (independent z h₀).2)
  let d:ℂ := (X 1 0:ℂ)*z+X 1 1
  have hh := congrArg (fun t:ℂ => Complex.im (t*conj d)) h
  change _=Complex.im ((w:ℂ)*d*conj d) at hh
  rw [mul_assoc (w:ℂ),Complex.mul_conj] at hh
  have hreal : ((w:ℂ)*(Complex.normSq d:ℂ)).im=w.im*Complex.normSq d := by simp
  rw [hreal] at hh
  have he : (X.det:ℝ)*z.im=w.im*Complex.normSq d := by
    change (X.det:ℝ)*(z:ℂ).im=w.im*Complex.normSq d
    rw [←hh,Matrix.det_fin_two]
    dsimp [d]
    simp only [Complex.mul_im,Complex.add_im,Complex.intCast_im,Complex.intCast_re,
      Complex.conj_im,Complex.conj_re,Complex.mul_re,Complex.add_re]
    push_cast
    simp only [UpperHalfPlane.coe_im]
    ring
  have hp : 0<(X.det:ℝ)*z.im := he.symm ▸ mul_pos w.im_pos (Complex.normSq_pos.mpr hn)
  exact_mod_cast pos_of_mul_pos_left hp z.im_pos.le

theorem imat (r:ℤ) (X:Mat) (i j:Fin 2) : (r • X) i j=r*X i j := by
  rw [Matrix.smul_apply,zsmul_eq_mul,Int.cast_id]

theorem Links.mix (hx:Links z w X) (hy:Links z w Y) (r s:ℤ) :
    Links z w (r • X + s • Y) := by
  unfold Links at *
  simp only [Matrix.add_apply,imat]
  push_cast
  linear_combination (r:ℂ)*hx+(s:ℂ)*hy

theorem Links.identify (hx:Links z w X) (hy:Links z w Y)
    (hl:X 1 0=Y 1 0) (hr:X 1 1=Y 1 1) : X=Y := by
  have h := hx.mix hy 1 (-1)
  rw [one_smul,neg_one_smul,←sub_eq_add_neg] at h
  exact sub_eq_zero.mp (h.zero (by simp [hl]) (by simp [hr]))

theorem Links.cramer (hx:Links z w X) (hy:Links z w Y) (hz:Links z w Z) :
    wedge X Y • Z = wedge Z Y • X + wedge X Z • Y := by
  have h : Links z w (wedge X Y • Z) := by simpa using hz.mix hz (wedge X Y) 0
  apply h.identify (hx.mix hy _ _) <;> simp only [wedge,Matrix.add_apply,imat] <;> ring

theorem det_mix (X Y:Mat) (u v:ℤ) :
    (u • X + v • Y).det = X.det*u^2 + cross X Y*u*v + Y.det*v^2 := by
  simp only [det_fin_two,Matrix.add_apply,imat,cross]
  ring

theorem Links.disc_neg (hx:Links z w X) (hy:Links z w Y) (hn:wedge X Y≠0) :
    disc X Y<0 := by
  have h₁ : 0<X.det := hx.det_pos (by intro e; apply hn; simp [e,wedge])
  have he : -(cross X Y) • X+(2*X.det) • Y≠0 := by
    intro h
    have hh : wedge X (-(cross X Y) • X + (2*X.det) • Y)=2*X.det*wedge X Y := by
      simp only [wedge,Matrix.add_apply,imat]
      ring
    rw [h,show wedge X 0=0 by simp [wedge]] at hh
    exact (mul_ne_zero (by omega : 2*X.det≠0) hn) hh.symm
  have h₂ := (hx.mix hy _ _).det_pos he
  rw [det_mix] at h₂
  apply neg_pos.mp
  apply pos_of_mul_pos_right _ h₁.le
  unfold disc
  linear_combination h₂

theorem nonsplit {F:Type*} [Field F] {a b c r s:F} (ha:a≠0)
    (hn:¬IsSquare (b^2-4*a*c)) (he:a*r^2+b*r*s+c*s^2=0) :
    r=0 ∧ s=0 := by
  by_cases h:s=0
  · rw [h,mul_zero,zero_pow (by decide:2≠0),mul_zero,add_zero,add_zero] at he
    exact ⟨eq_zero_of_pow_eq_zero (mul_eq_zero.mp he |>.resolve_left ha),h⟩
  exfalso
  apply hn
  refine ⟨(2*a*r+b*s)/s,?_⟩
  field_simp
  linear_combination -4*a*he

theorem Links.line (hx:Links z w X) (hz:Links z w Z)
    (h:wedge X Z=0) (j:Fin 2) :
    X 1 j • Z= Z 1 j • X := by
  have ha : Links z w (X 1 j • Z) := by simpa using hz.mix hz (X 1 j) 0
  have hb : Links z w (Z 1 j • X) := by simpa using hx.mix hx (Z 1 j) 0
  unfold wedge at h
  apply ha.identify hb
  · fin_cases j
    · simp [mul_comm]
    · simp
      linear_combination -h
  · fin_cases j
    · simp
      linear_combination h
    · simp
      <;> ring

def Bad (z w:ℍ) (r D:ℤ) : Prop :=
  r≠0 ∧ D<0 ∧ ∀(q:ℕ) [Fact q.Prime], (r:ZMod q)≠0 → ¬IsSquare (D:ZMod q) →
    ∀ Z:Mat, Links z w Z → Z.det=(q:ℤ)^2 → ∀ i j,(Z i j:ZMod q)=0

theorem finite_obstruction (z w:ℍ) : ∃ r D:ℤ, Bad z w r D := by
  by_cases hx : ∃X:Mat,Links z w X ∧ X≠0
  case neg =>
    refine ⟨1,-1,one_ne_zero,by decide,?_⟩
    intro q _ _ _ Z hZ _ i j
    have h : Z=0 := Classical.byContradiction fun h=>hx ⟨Z,hZ,h⟩
    simp [h]
  obtain ⟨X,hX,hne⟩ := hx
  have ha := (hX.det_pos hne).ne'
  by_cases hy : ∃Y:Mat,Links z w Y ∧ wedge X Y≠0
  case neg =>
    obtain ⟨j,hj⟩ : ∃j:Fin 2,X 1 j≠0 := by
      by_contra! h
      exact hne (hX.zero (h 0) (h 1))
    refine ⟨X.det*X 1 j,-1,mul_ne_zero ha hj,by decide,?_⟩
    intro q _ h _ Z hZ hdet r s
    rw [Int.cast_mul,ne_eq,mul_eq_zero,not_or] at h
    have hl := hX.line hZ (Classical.byContradiction fun e => hy ⟨Z,hZ,e⟩) j
    have he : (X 1 j)^2*(q:ℤ)^2=(Z 1 j)^2*X.det := by
      rw [←hdet]
      have hh := congrArg Matrix.det hl
      simp only [det_fin_two,imat] at hh ⊢
      linear_combination hh
    have hz := congrArg (fun a:ℤ=>(a:ZMod q)) he
    simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast] at hz
    rw [ZMod.natCast_self,zero_pow (by decide:2≠0),mul_zero] at hz
    have hu : (Z 1 j:ZMod q)=0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hz.symm).resolve_right h.1)
    have hw := congrArg (fun M:Mat => (M r s:ZMod q)) hl
    simp only [imat,Int.cast_mul,hu,zero_mul] at hw
    exact (mul_eq_zero.mp hw).resolve_left h.2
  obtain ⟨Y,hY,hne'⟩ := hy
  refine ⟨X.det*wedge X Y,disc X Y,mul_ne_zero ha hne',hX.disc_neg hY hne',?_⟩
  intro q _ h hn Z hZ hdet i j
  rw [Int.cast_mul,ne_eq,mul_eq_zero,not_or] at h
  have hl := hX.cramer hY hZ
  have hd : X.det*(wedge Z Y)^2+cross X Y*wedge Z Y*wedge X Z+Y.det*(wedge X Z)^2 =
      (wedge X Y)^2*(q:ℤ)^2 := by
    rw [←hdet,←det_mix,←hl]
    simp only [det_fin_two,imat]
    ring
  have hm := congrArg (fun a:ℤ=>(a:ZMod q)) hd
  unfold disc at hn
  simp only [Int.cast_sub,Int.cast_add,Int.cast_pow,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat] at hn hm
  rw [ZMod.natCast_self,zero_pow (by decide:2≠0),mul_zero] at hm
  obtain ⟨hr,hs⟩ := nonsplit h.1 hn hm
  have hw := congrArg (fun M:Mat => (M i j:ZMod q)) hl
  simp only [imat,Matrix.add_apply,Int.cast_mul,Int.cast_add,hr,hs,
    zero_mul,add_zero] at hw
  exact (mul_eq_zero.mp hw).resolve_left h.2

theorem forbid (B:Finset ℍ) (N:ℕ) (hn:N≠0) :
    ∃ q:ℕ,q.Prime ∧ 3<q ∧ ¬q∣N ∧
    ∀ z∈B,∀ w∈B,∀Z:Mat, Links z w Z → Z.det=(q:ℤ)^2 →
      ∀i j,(Z i j:ZMod q)=0 := by
  choose r D h using finite_obstruction
  let Y := B ×ˢ B
  let M := 6*N*∏ zw ∈ Y, (r zw.1 zw.2).natAbs
  let S := Y.image (fun zw => D zw.1 zw.2)
  let sgn := fun a:ℤ => if a<0 then (-1:ℤ) else 1
  have hd : ∀t∈S,t<0 := by
    intro t ht
    obtain ⟨⟨z,w⟩,_,rfl⟩ := Finset.mem_image.mp ht
    exact (h z w).2.1
  have hm : 0<M := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hn))
     (Finset.prod_pos (fun i _ => Int.natAbs_pos.mpr (h i.1 i.2).1))
  obtain ⟨q,hq,hq2,hqM,hpred⟩ := select_prime_realizing_generator_signs S
    (fun t ht=>(hd t ht).ne) M hm sgn (by intro z;unfold sgn;split <;> simp)
  let : Fact q.Prime := ⟨hq⟩
  have hq3 : q≠3 := by
    rintro rfl
    exact hqM (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide:3∣6) N) _)
  have hqN : ¬q∣N := fun e => hqM (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right e 6) _)
  refine ⟨q,hq,by have := hq.two_le;omega,hqN,?_⟩
  intro z hz w hw
  have hy : (z,w)∈Y := Finset.mem_product.mpr ⟨hz,hw⟩
  refine (h z w).2.2 q ?_ ?_
  · intro h₀
    have hh : q∣(r z w).natAbs := (Int.natCast_dvd).mp
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h₀)
    exact hqM (dvd_mul_of_dvd_right (hh.trans
      (Finset.dvd_prod_of_mem (fun i : ℍ × ℍ => (r i.1 i.2).natAbs) hy)) _)
  · apply (legendreSym.eq_neg_one_iff q).mp
    rw [jacobiSym.legendreSym.to_jacobiSym,hpred _ (Finset.mem_image.mpr ⟨(z,w),hy,rfl⟩)]
    simp [predictedJacobi,sgn,(h z w).2.1,not_lt.mpr (Int.natCast_nonneg _)]

theorem Links.compose (h:Links z w X) (h':Links w u Y) :
    Links z u (Y*X) := by
  unfold Links at *
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  push_cast
  linear_combination ((Y 0 0:ℂ)-u*Y 1 0)*h + ((X 1 0:ℂ)*z+X 1 1)*h'

theorem modular (γ:SL(2,ℤ)) (z:ℍ) : Links z (γ•z) γ.val := by
  have h : ((γ•z:ℍ):ℂ)=((γ 0 0:ℂ)*z+(γ 0 1:ℂ))/((γ 1 0:ℂ)*z+(γ 1 1:ℂ)) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp
  have hn : (γ 1 0:ℂ)*z+(γ 1 1:ℂ) ≠ 0 := by
    intro he
    rw [he,div_zero] at h
    exact (γ•z:ℍ).ne_zero h
  exact ((eq_div_iff hn).mp h).symm

theorem Links.rebase (h:Links z w X) (α β:SL(2,ℤ)) :
    Links (α•z) (β•w) (β.val*(X*(α⁻¹).val)) := by
  have ha := modular α⁻¹ (α•z)
  rw [inv_smul_smul] at ha
  exact (ha.compose h).compose (modular β w)

def avoider (B:Finset ℍ) (q:ℕ) : Prop :=
  ∀ z w:ℍ,∀ X:Mat,Links z w X → X.det=(q:ℤ)^2 →
    (∃i j,(X i j:ZMod q)≠0) →
      (∃γ:SL(2,ℤ),γ•z∈B) → ∀γ:SL(2,ℤ),γ•w∉B

theorem clean_prime (B:Finset ℍ) (N:ℕ) (hn:N≠0) :
    ∃q:ℕ,q.Prime ∧ 3<q ∧ ¬q∣N ∧ avoider B q := by
  obtain ⟨q,hq,hl,hn',ha⟩ := forbid B N hn
  refine ⟨q,hq,hl,hn',?_⟩
  rintro z w X hX hdet ⟨i,j,hnz⟩ ⟨α,hα⟩ β hβ
  let T : Mat := β.val*(X*(α⁻¹).val)
  have ht : T.det=(q:ℤ)^2 := by
    rw [show T=β.val*(X*(α⁻¹).val) from rfl,det_mul,det_mul,β.property,
      (α⁻¹).property,hdet,mul_one,one_mul]
  have he := ha _ hα _ hβ T (hX.rebase α β) ht
  have e : X=(β⁻¹).val*(T*α.val) := by
    have hba : (β⁻¹).val*β.val=1 := congrArg Subtype.val (inv_mul_cancel β)
    have haa : (α⁻¹).val*α.val=1 := congrArg Subtype.val (inv_mul_cancel α)
    unfold T
    rw [mul_assoc β.val,mul_assoc X,haa,mul_one,←mul_assoc,hba,one_mul]
  apply hnz
  rw [e]
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Int.cast_add,Int.cast_mul,he,mul_zero,
      zero_mul,zero_add]

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end

/-! A base-point-free pair of holomorphic modular functions
has a finite Bézout certificate using the single full-level j-coordinate.
In the certificate only integer linear combinations of the two functions
are raised to positive powers. All complex coefficients can therefore be
projected at once to the algebraic closure at CM points. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 990000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
open UpperHalfPlane Polynomial ReciprocalSums.ModularForms Filter CongruenceSubgroup
open scoped Topology Classical MatrixGroups Manifold

inductive Built (f g:ℍ→ℂ) : (ℍ→ℂ) → Prop
  | zero : Built f g 0
  | add {a b:ℍ→ℂ} : Built f g a → Built f g b → Built f g (a+b)
  | term (p:ℂ[X]) (t k:ℕ) :
      Built f g (fun z=>p.eval (jv z)*(-(f z+(t:ℂ)*g z))^(k+1))

variable {f g u:ℍ→ℂ}

theorem Built.poly (h:Built f g u) (r:ℂ[X]) :
    Built f g (fun z=>r.eval (jv z)*u z) := by
  induction h with
  | zero => simp only [Pi.zero_apply,mul_zero]; exact .zero
  | @add a b _ _ ha hb =>
    simp only [Pi.add_apply,mul_add]
    exact .add ha hb
  | term p t k =>
    simpa only [eval_mul,mul_assoc] using Built.term (f:=f) (g:=g) (r*p) t k

theorem Built.sum {I:Type*} (s:Finset I) {F:I→ℍ→ℂ} (h:∀i∈s,Built f g (F i)) :
    Built f g (fun z=>∑i∈s,F i z) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    simp only [Finset.sum_insert hi]
    exact .add h.1 (ih h.2)

def eliminant (f g:ℍ→ℂ) : Ideal ℂ[X] where
  carrier := {p | Built f g (fun z=>p.eval (jv z))}
  zero_mem' := by change Built f g (fun z=>(0:ℂ[X]).eval (jv z));simp only [eval_zero];exact .zero
  add_mem' := by
    intro p r hp hr
    change Built f g (fun z=>(p+r).eval (jv z))
    simp only [eval_add]
    exact .add hp hr
  smul_mem' := by
    intro r p hp
    change Built f g (fun z=>(r*p).eval (jv z))
    simp only [eval_mul]
    exact Built.poly (u:=fun z=>p.eval (jv z)) hp r

section
variable {I:Type} [Fintype I]

def sym (F:I→ℍ→ℂ) (k:ℕ) (z:ℍ) : ℂ :=
  ∑ s:Finset I, if s.card=k then ∏ i∈sᶜ,F i z else 0

theorem sym_zero (F:I→ℍ→ℂ) (z:ℍ) : sym F 0 z=∏i,F i z := by
  simp [sym,Finset.card_eq_zero]

theorem sym_sum (F:I→ℍ→ℂ) (z:ℍ) (x:ℂ) :
    (∏i,(x+F i z))=∑ k∈Finset.range (Fintype.card I+1),sym F k z*x^k := by
  rw [Fintype.prod_add]
  simp only [sym,Finset.sum_mul]
  rw [Finset.sum_comm (s:=Finset.range (Fintype.card I+1))]
  refine Finset.sum_congr rfl ?_
  intro s _
  have h:s.card<Fintype.card I+1 := Nat.lt_succ_of_le (Finset.card_le_univ _)
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_range,h,ite_true,Finset.prod_const]
  exact mul_comm _ _

theorem sym_perm (F:I→ℍ→ℂ) (k:ℕ) {z w:ℍ} (e:Equiv.Perm I)
    (h:∀i,F i z=F (e i) w) : sym F k z=sym F k w := by
  apply Fintype.sum_equiv e.finsetCongr
  intro s
  rw [Equiv.finsetCongr_apply,Finset.card_map]
  split
  · refine Finset.prod_equiv e ?_ (fun i _=>h i)
    intro i
    simp
  · rfl

theorem sym_regular (F:I→ℍ→ℂ) (hf:∀i,ReciprocalSums.ModularForms.Regular (F i)) (k:ℕ) :
    ReciprocalSums.ModularForms.Regular (sym F k) := by
  apply ReciprocalSums.ModularForms.Regular.sum Finset.univ (F:=fun s:Finset I=>fun z=>if s.card=k then ∏i∈sᶜ,F i z else 0)
  intro s _
  by_cases h:s.card=k
  · simp only [h,ite_true]
    exact ReciprocalSums.ModularForms.Regular.prod sᶜ (F:=F) fun i _=>hf i
  · simp only [h,ite_false]
    exact ReciprocalSums.ModularForms.Regular.const _

theorem sym_md (F:I→ℍ→ℂ) (hf:∀i,MDiff (F i)) (k:ℕ) :
    MDiff (sym F k) := by
  let U (s:Finset I) := if s.card=k then ∏i∈sᶜ,F i else (0:ℍ→ℂ)
  have eq : sym F k=∑s,U s := by
    funext z
    rw [Finset.sum_apply]
    simp [U,sym,ite_apply,Finset.prod_apply]
  rw [eq]
  apply MDifferentiable.sum
  intro s _
  unfold U
  split
  · exact MDifferentiable.prod fun i _=>hf i
  · exact mdifferentiable_const

theorem certificate {F:I→ℍ→ℂ} (t:ℕ)
    (hv:∀i,ReciprocalSums.ModularForms.Regular (F i)) (hd:∀i,MDiff (F i))
    (hf:∀γ:SL(2,ℤ),∃e:Equiv.Perm I,∀i z,F i (γ•z)=F (e i) z)
    (e:I) (he:∀z,F e z=f z+(t:ℂ)*g z) :
    ∃p∈eliminant f g,∀z,p.eval (jv z)=∏i,F i z := by
  have hsym (k:ℕ) : Fixed (sym F k) := by
    intro γ z
    obtain ⟨a,ha⟩ := hf γ
    exact sym_perm _ _ a (fun i=>ha i z)
  choose p hp using fun k=>polynomial_of_slow (hsym k) (sym_md F hd k) (sym_regular F hv k).slow
  refine ⟨p 0,?_,fun z=>(hp 0 z).symm.trans (sym_zero F z)⟩
  let V (k:ℕ) (z:ℍ) := (-p (k+1)).eval (jv z)*(-(f z+(t:ℂ)*g z))^(k+1)
  have hh (z:ℍ) : (p 0).eval (jv z)=∑k∈Finset.range (Fintype.card I),V k z := by
    let x := -(f z+(t:ℂ)*g z)
    have hz : (∏i,(x+F i z))=0 :=
      Finset.prod_eq_zero (Finset.mem_univ e) (by rw [he];exact neg_add_cancel _)
    rw [sym_sum,Finset.sum_range_succ',pow_zero,mul_one] at hz
    simp only [hp] at hz
    simp only [V,eval_neg,neg_mul,Finset.sum_neg_distrib]
    dsimp only [x] at hz
    linear_combination hz
  change Built f g (fun z=>(p 0).eval (jv z))
  rw [funext hh]
  exact Built.sum _ (F:=V) fun k _=>Built.term _ t k
end

structure Hol (N:ℕ) (f:ℍ→ℂ) : Prop where
  fixed : ∀ γ:SL(2,ℤ), γ∈Gamma0 N → ∀z,f (γ•z)=f z
  regular : ∀γ:SL(2,ℤ),ReciprocalSums.ModularForms.Regular (fun z=>f (γ•z))
  holo : MDiff f

variable {N:ℕ}

theorem generator_ne (hN:1<N) (hf:Hol N f) (hg:Hol N g)
    (hfg:∀z,f z=0 → g z≠0) (c:ℂ) : ∃p∈eliminant f g,p.eval c≠0 := by
  obtain ⟨z,hz⟩ := Velu.j_surjective c
  change jv z=c at hz
  let : NeZero N := ⟨by omega⟩
  let I := SL(2,ℤ) ⧸ Gamma0 N
  let : Fintype I := Fintype.ofFinite _
  let e : I := QuotientGroup.mk (1 : SL(2,ℤ))
  let r (i : I) : SL(2,ℤ) := if i=e then 1 else i.out⁻¹
  have he : r e = 1 := ite_eq_left rfl
  have hR (i : I) : (QuotientGroup.mk ((r i)⁻¹) : I)=i := by
    by_cases h : i=e
    · rw [h,he,inv_one]
    simp only [r,ite_eq_right h,inv_inv]
    exact Quotient.out_eq i
  have one (i:I) : ∀ᶠ t:ℕ in atTop,f (r i•z)+(t:ℂ)*g (r i•z)≠0 := by
    by_cases h:g (r i•z)=0
    · exact Eventually.of_forall fun t => by
        rw [h,mul_zero,add_zero]
        exact fun h'=>hfg _ h' h
    by_cases H:∃t:ℕ,f (r i•z)+(t:ℂ)*g (r i•z)=0
    · obtain ⟨t,ht⟩ := H
      filter_upwards [eventually_gt_atTop t] with s hs heq
      have h' : (s:ℂ)*g (r i•z)=(t:ℂ)*g (r i•z) := by linear_combination heq-ht
      exact hs.ne' (Nat.cast_injective (mul_right_cancel₀ h h'))
    exact Eventually.of_forall fun t heq=>H ⟨t,heq⟩
  obtain ⟨t,ht⟩ := (eventually_all.mpr one).exists
  let F (i:I) (z:ℍ) := f (r i•z)+(t:ℂ)*g (r i•z)
  have hperm (γ:SL(2,ℤ)) : ∃a:Equiv.Perm I,∀i z,F i (γ•z)=F (a i) z := by
    let π : Equiv.Perm I := MulAction.toPerm γ⁻¹
    refine ⟨π,?_⟩
    intro i z
    have hγ : r i * γ * (r (π i))⁻¹ ∈ Gamma0 N := by
      have hm : (QuotientGroup.mk ((r i*γ)⁻¹) : I) =
          (QuotientGroup.mk ((r (π i))⁻¹) : I) := by
        rw [hR,mul_inv_rev]
        change γ⁻¹ • (QuotientGroup.mk ((r i)⁻¹) : I) = _
        rw [hR]
        rfl
      simpa only [inv_inv] using (QuotientGroup.eq.mp hm)
    have hi : r i • (γ • z) = (r i*γ*(r (π i))⁻¹) • (r (π i) • z) := by
      rw [←mul_smul,←mul_smul,inv_mul_cancel_right]
    unfold F
    rw [hi,hf.fixed _ hγ,hg.fixed _ hγ]
  have hmd (i:I) : MDiff (F i) := by
    intro z
    exact mdifferentiableAt_iff.mpr (AnalyticAt.differentiableAt
      (A.act (r i) (a_of_diff (f:=fun x=>f x+(t:ℂ)*g x)
        (hf.holo.add (mdifferentiable_const.mul hg.holo)) (r i • z))))
  obtain ⟨p,hp,hval⟩ := certificate (f:=f) (g:=g) (F:=F) t
    (fun i=>(hf.regular _).add ((ReciprocalSums.ModularForms.Regular.const _).mul (hg.regular _))) hmd hperm e
    (by intro y;simp [F,he])
  refine ⟨p,hp,?_⟩
  rw [←hz,hval]
  exact Finset.prod_ne_zero_iff.mpr fun i _=>ht i

theorem bezout (hN:1<N) (hf:Hol N f) (hg:Hol N g) (hfg:∀z,f z=0 → g z≠0) :
    Built f g 1 := by
  let S := eliminant f g
  let p := Submodule.IsPrincipal.generator S
  have hu : IsUnit p := by
    rw [Polynomial.isUnit_iff_degree_eq_zero]
    by_contra h
    obtain ⟨c,hc⟩ := IsAlgClosed.exists_root p h
    obtain ⟨r,hr,hne⟩ := generator_ne hN hf hg hfg c
    obtain ⟨s,hs⟩ : p ∣ r := (Submodule.IsPrincipal.mem_iff_generator_dvd S).mp hr
    exact hne (by rw [hs,eval_mul,show p.eval c=0 from hc,zero_mul])
  have h : (1:ℂ[X])∈S := (Submodule.IsPrincipal.mem_iff_generator_dvd S).mpr hu.dvd
  change Built f g (fun z=>(1:ℂ[X]).eval (jv z)) at h
  simp only [eval_one] at h
  exact h

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end

/-! The same integer B works at every old CM point, in every
residue field and for all auxiliary primes larger than B. We need no
integral model at the cusps and do not assume coefficients of a complex
modular-function norm algebraic. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
open UpperHalfPlane Polynomial ReciprocalSums.ModularForms Filter CongruenceSubgroup
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.CM
open scoped Topology Classical MatrixGroups Manifold

def Retraction (ιc:AA→+*ℂ) (l:ℂ→+AA) : Prop :=
  (∀x:AA,l (ιc x)=x) ∧ ∀a:ℂ,∀x:AA,l (a*ιc x)=l a*x

theorem retract (ιc:AA→+*ℂ) : ∃l:ℂ→+AA,Retraction ιc l := by
  let _ : Algebra AA ℂ := ιc.toAlgebra
  let i := Algebra.linearMap AA ℂ
  have hi : LinearMap.ker i=⊥ := LinearMap.ker_eq_bot.mpr ιc.injective
  obtain ⟨l,hl⟩ := LinearMap.exists_leftInverse_of_injective i hi
  refine ⟨l.toAddMonoidHom,fun x=>LinearMap.congr_fun hl x,?_⟩
  intro a x
  have e := l.map_smul x a
  change l (ιc x*a)=x*l a at e
  change l (a*ιc x)=l a*x
  rw [mul_comm,mul_comm (l a),e]

variable {ιc:AA→+*ℂ} {l:ℂ→+AA}

theorem project_bound (hl:Retraction ιc l) (p:ℂ[X]) :
    ∃ B:ℕ,∀q:ℕ,B<q→∀ (k:Type) [Field k] [CharP k q] (ρ:ZI→+*k),
      ∀x:AA,x∈store ρ → l (p.eval (ιc x))∈store ρ := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    obtain ⟨B,hB⟩ := hp
    obtain ⟨C,hC⟩ := hr
    refine ⟨max B C,?_⟩
    intro q hq k _ _ ρ x hx
    rw [eval_add,map_add]
    exact (store ρ).add_mem (hB _ (max_lt_iff.mp hq).1 _ ρ x hx)
      (hC _ (max_lt_iff.mp hq).2 _ ρ x hx)
  | monomial n c =>
    obtain ⟨B,hB⟩ := finite_denominator (l c)
    refine ⟨B,?_⟩
    intro q hq k _ _ ρ x hx
    rw [eval_monomial,←map_pow,hl.2]
    exact (store ρ).mul_mem (hB q hq k ρ) ((store ρ).pow_mem hx n)

variable {f g u:ℍ→ℂ}

theorem built_bound (hl:Retraction ιc l) (hu:Built f g u) :
    ∃ B:ℕ,∀q:ℕ,B<q→∀ (k:Type) [Field k] [CharP k q] (ρ:ZI→+*k),
      ∀z:ℍ,∀x y w:AA, jv z=ιc x→x∈store ρ→f z=ιc y → g z=ιc w→
          Sp ρ y 0→Sp ρ w 0→Sp ρ (l (u z)) 0 := by
  induction hu with
  | zero =>
    refine ⟨0,?_⟩
    intro q _ k _ _ ρ z x y w _ _ _ _ _ _
    simpa using Sp.zero ρ
  | @add a b _ _ ha hb =>
    obtain ⟨B,hB⟩ := ha
    obtain ⟨C,hC⟩ := hb
    refine ⟨max B C,?_⟩
    intro q hq k _ _ ρ z x y w he hx hf hg hy hw
    rw [Pi.add_apply,map_add]
    simpa only [add_zero] using (hB _ (max_lt_iff.mp hq).1 _ ρ z x y w he hx hf hg hy hw).add
      (hC _ (max_lt_iff.mp hq).2 _ ρ z x y w he hx hf hg hy hw)
  | term p t n =>
    obtain ⟨B,hB⟩ := project_bound hl p
    refine ⟨B,?_⟩
    intro q hq k _ _ ρ z x y w he hx hf hg hy hw
    have ht : Sp ρ (t:AA) (t:k) := by simpa using Sp.integral ρ (t:ZI)
    have hv : Sp ρ (-(y+t*w)) 0 := by simpa using (hy.add (ht.mul hw)).neg
    have hu (r:ℕ) : Sp ρ ((-(y+t*w))^(r+1)) 0 := by
      induction r with
      | zero => simpa using hv
      | succ r ih => simpa only [pow_succ,mul_zero] using ih.mul hv
    have ee : -(f z+(t:ℂ)*g z)=ιc (-(y+t*w)) := by rw [hf,hg,map_neg,map_add,map_mul,map_natCast]
    dsimp only
    rw [he,ee,←map_pow,hl.2]
    obtain ⟨d,hd⟩ := mem_store.mp (hB q hq k ρ x hx)
    simpa only [mul_zero] using hd.mul (hu n)

theorem prevent {N:ℕ} (hN:1<N) (hf:Hol N f) (hg:Hol N g)
    (hfg:∀z,f z=0 → g z≠0) (ιc:AA→+*ℂ) :
    ∃ B:ℕ,∀q:ℕ,B<q→∀ (k:Type) [Field k] [CharP k q] (ρ:ZI→+*k),
      ∀z:ℍ,∀x y w:AA, jv z=ιc x→x∈store ρ→f z=ιc y → g z=ιc w→
          Sp ρ y 0→Sp ρ w 0→False := by
  obtain ⟨l,hl⟩ := retract ιc
  obtain ⟨B,hB⟩ := built_bound hl (bezout hN hf hg hfg)
  refine ⟨B,?_⟩
  intro q hq k _ _ ρ z x y w he hx hf hg hy hw
  have h := hB q hq k ρ z x y w he hx hf hg hy hw
  have h₁ : l 1=1 := by simpa using hl.1 1
  rw [Pi.one_apply,h₁] at h
  exact one_ne_zero ((Sp.one ρ).unique h)

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end

/-! The true integral-coordinate chart and one fixed square-index
branch have no simultaneous vanishing at any algebraic point, over all
sufficiently large residue characteristics where the first j is integral. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
open UpperHalfPlane Polynomial ReciprocalSums.ModularForms Filter CongruenceSubgroup
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.CM
open scoped Topology Classical MatrixGroups Manifold
variable {N r p:ℕ}

def head (M:Model) (N:ℕ) (z:ℍ) := chart M N z 2

theorem head_hol (M:Model) (hN:1<N) : Hol N (head M N) := by
  have ev (z:ℍ) : head M N z = iev (second hN) z (M 2) := by
    rw [head,chart_val M hN];rfl
  constructor
  · intro γ hγ z
    rw [ev,ev,iev,iev,jv_fixed γ z,fixed_second hN γ hγ]
  · intro γ
    simp_rw [ev]
    exact iev_regular (M 2) hN γ
  · intro z
    have ha : A (head M N) z := by
      apply (chart_holo M hN 2 _ z.im_pos).congr
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
      simp only [Function.comp_apply,head,ofComplex_apply_of_im_pos hw]
    exact mdifferentiableAt_iff.mpr (AnalyticAt.differentiableAt ha)

theorem level_weaken (hd:N∣r) {γ:SL(2,ℤ)} (hg:γ∈Gamma0 r) : γ∈Gamma0 N :=
  mem_level.mpr ((Int.natCast_dvd_natCast.mpr hd).trans (mem_level.mp hg))

theorem Hol.weaken {f:ℍ→ℂ} (h:Hol N f) (hd:N∣r) : Hol r f :=
  ⟨fun γ hg=>h.fixed γ (level_weaken hd hg),h.regular,h.holo⟩

theorem shifted_hol (M:Model) (hN:1<N) (hr:1<r) :
    Hol (N*r) (fun z=>head M N (mulN hr z)) := by
  have hL : 1<N*r := one_lt_mul_of_lt_of_le hN hr.le
  let W (z:ℍ) : Fin 2→ℂ := ![second hr z,second hL z]
  have ev (z:ℍ) : head M N (mulN hr z)=coords M (W z) 2 := by
    rw [head,chart_val M hN]
    have h : otherZ hN (mulN hr z)=mulN hL z := by
      apply UpperHalfPlane.ext
      change (N:ℂ)*((r:ℂ)*z)=((N*r:ℕ):ℂ)*z
      rw [Nat.cast_mul,mul_assoc]
    rw [bothJ,h]
    rfl
  constructor
  · intro γ hg z
    rw [ev,ev]
    have h : W (γ•z)=W z := by
      unfold W
      rw [fixed_second hr γ (level_weaken (dvd_mul_left r N) hg),fixed_second hL γ hg]
    rw [h]
  · intro γ
    simp_rw [ev]
    have hpair (i:Fin 2) : ReciprocalSums.ModularForms.Regular (fun z=>W (γ•z) i) := by
      fin_cases i
      · exact regular_second hr γ
      · exact regular_second hL γ
    unfold coords
    generalize M 2=p
    induction p using MvPolynomial.induction_on with
    | C k =>
      simp only [MvPolynomial.eval₂Hom_C]
      exact ReciprocalSums.ModularForms.Regular.const _
    | add p q hp hq =>
      simp only [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      simp only [map_mul,MvPolynomial.eval₂Hom_X']
      exact hp.mul (hpair i)
  · intro z
    have h : AnalyticAt ℂ (fun w:ℂ=>chart M N w 2) ((r:ℂ)*z) :=
      chart_holo M hN 2 _ (mulN hr z).im_pos
    have h' := h.comp (f:=fun w:ℂ=>(r:ℂ)*w) (x:=(z:ℂ)) (by fun_prop)
    refine mdifferentiableAt_iff.mpr (AnalyticAt.differentiableAt (h'.congr ?_))
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simp only [Function.comp_apply,head,mulN,ofComplex_apply_of_im_pos hw]

def Safety (M:Model) (N p B:ℕ) (hp:1<p^2) (ιc:AA→+*ℂ) : Prop :=
  ∀q:ℕ,B<q→∀ (k:Type) [Field k] [CharP k q] (ρ:ZI→+*k),
    ∀z:ℍ,∀x y w:AA, jv z=ιc x→x∈store ρ→head M N z=ιc y→head M N (mulN hp z)=ιc w→
        Sp ρ y 0→Sp ρ w 0→False

theorem shield (M:Model) (hN:1<N)
    (he:∀ᶠ z:ℍ in atImInfty,chart M N z 2≠0) :
    ∃p:ℕ,p.Prime ∧ 3<p ∧ ¬p∣N ∧ ∃hp:1<p^2,∀ιc:AA→+*ℂ,∃B:ℕ,Safety M N p B hp ιc := by
  obtain ⟨S,hS⟩ := chart_finite M hN he
  obtain ⟨p,hp,hp3,hn,hpS⟩ := clean_prime S N (by omega)
  have hh:1<p^2 := one_lt_pow₀ hp.one_lt (by decide)
  refine ⟨p,hp,hp3,hn,hh,?_⟩
  have hfg (z:ℍ) (hz:head M N z=0) : head M N (mulN hh z)≠0 := by
    intro hw
    obtain ⟨β,hβ⟩ := hS _ hw
    let X:Mat := !![(p:ℤ)^2,0;0,1]
    have hX : Links z (mulN hh z) X := by
      simp [Links,X,mulN]
    have hdet : X.det=(p:ℤ)^2 := by simp [X,Matrix.det_fin_two]
    let _:Fact p.Prime := ⟨hp⟩
    have hnz : (X 1 1:ZMod p)≠0 := by simp [X]
    exact hpS _ _ X hX hdet ⟨1,1,hnz⟩ (hS z hz) β hβ
  intro ιc
  exact prevent (one_lt_mul_of_lt_of_le hN hh.le)
    ((head_hol M hN).weaken (dvd_mul_right _ _)) (shifted_hol M hN hh) hfg ιc

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end
