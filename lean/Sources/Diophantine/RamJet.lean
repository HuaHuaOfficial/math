import DotsRamLang

/-! The CM input for the integral functional equation: a true
horizontal orbit, both tangent units, and the compatible unit derivative. -/
set_option maxHeartbeats 1500000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate.Wire
open scoped Classical Topology
open IsUltrametricDist Filter
local notation "K₂" => ℂ_[2]
local notation "D" => ℤ → K₂

open DyadicMarker

def A (c:D) : D := c-24*step 1 c-2048*(step 1 c)^2
def B (c:D) : D := 1 + 48*c + 8192*c*step 1 c

structure Centre (c:D) : Prop where
  good : c∈coeffs
  norm : ∀ i,‖c i‖=1
  law : c^2=step 1 c*(1+(48+4096*step 1 c)*c)

theorem centre {z:K₂} {p:ℕ} (h:Fingerprint p z) :
    ∃ c:D, Centre c ∧ c 0=z⁻¹ := by
  obtain ⟨d,x,hd,hx,hu,he,hr,_⟩ := h
  have hd' : 0 < (d:ℤ) := by exact_mod_cast hd
  let r := fun i:ℤ=>(i%(d:ℤ)).toNat
  have adr (i:ℤ) : (r i:ℤ)=i%(d:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hd'.ne')
  have hnext (i:ℤ) : x (r (i+1))=x (r i+1) := by
    have hlo := Int.emod_nonneg i hd'.ne'
    have hlt := Int.emod_lt_of_pos i hd'
    have hh := (Int.mod_modEq i (d:ℤ)).symm.add_right 1
    have ht : r (i+1) = r ((r i:ℤ)+1) := by
      rw [adr];unfold r;rw [hh.eq]
    rw [ht]
    by_cases h : r i+1=d
    · rw [show (r i:ℤ)+1=(d:ℤ) by omega,h,show r d=0 by simp [r]]
      simpa using (hr 1).symm
    have hi : r ((r i:ℤ)+1)=r i+1 := by
      have hm := adr i
      unfold r
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    rw [hi]
  let c := fun i:ℤ=>(x (r i))⁻¹
  have hn (i:ℤ) : ‖c i‖=1 := by unfold c;rw [norm_inv,hu,inv_one]
  have law : c^2=step 1 c*(1+(48+4096*step 1 c)*c) := by
    ext i
    have h₀ (j:ℕ) : x j≠0 := norm_ne_zero_iff.mp (by rw [hu];norm_num)
    change ((x (r i))⁻¹)^2=(x (r (i+1)))⁻¹*(1+(48+4096*(x (r (i+1)))⁻¹)*(x (r i))⁻¹)
    rw [hnext]
    field_simp [h₀ (r i),h₀ (r i+1)]
    linear_combination (he (r i))
  have ds : delta c = -(24*c*step 1 c + 2048*c*(step 1 c)^2) := by
    apply cancel_two;rw [two_delta,law];ring
  refine ⟨c,⟨mem.mpr ⟨?_,?_⟩,hn,law⟩,by simp [c,r,hx]⟩
  · apply slow_of_period hd'
    intro i j hij
    unfold c r;rw [hij.eq]
  intro n
  induction n with
  | zero => exact zero_iff.mpr (fun i=>(hn i).le)
  | succ n ih =>
    refine more.mpr ⟨ih,?_⟩
    rw [ds]
    have ht := shift_stage 1 ih
    let L := stage n
    exact L.neg_mem (L.add_mem (L.mul_mem (L.mul_mem (ofNat_mem L 24) ih) ht)
      (L.mul_mem (L.mul_mem (ofNat_mem L 2048) ih) (L.pow_mem ht _)))

theorem unit_near {x y:D} (h:∀i,‖x i‖=1) (e:y∈coeffs) : ∀i, ‖(x+2*y) i‖=1 := by
  intro i
  have ht : ‖2*y i‖<‖x i‖ := by
    rw [norm_mul,two_norm,h]
    exact (mul_le_of_le_one_right (by norm_num : (0:ℝ)≤1/2) (bound e i)).trans_lt
      (by norm_num)
  change ‖x i+2*y i‖=1
  rw [norm_add_eq_max_of_norm_ne_norm ht.ne',max_eq_left ht.le,h]

variable {c:D}
theorem Centre.left (h:Centre c) : A c∈coeffs ∧ ∀i,‖A c i‖=1 := by
  have ht := shift 1 h.good
  let y := -(12*step 1 c+1024*(step 1 c)^2)
  have hy : y∈coeffs := coeffs.neg_mem
    (coeffs.add_mem (coeffs.mul_mem (ofNat_mem coeffs 12) ht)
      (coeffs.mul_mem (ofNat_mem coeffs 1024) (coeffs.pow_mem ht _)))
  rw [show A c=c+2*y by unfold A y;ring]
  exact ⟨coeffs.add_mem h.good (coeffs.mul_mem (ofNat_mem coeffs 2) hy),unit_near h.norm hy⟩

theorem Centre.right (h:Centre c) : B c∈coeffs ∧ ∀i,‖B c i‖=1 := by
  let y := 24*c+4096*c*step 1 c
  have hy : y∈coeffs := coeffs.add_mem (coeffs.mul_mem (ofNat_mem coeffs 24) h.good)
    (coeffs.mul_mem (coeffs.mul_mem (ofNat_mem coeffs 4096) h.good) (shift 1 h.good))
  rw [show B c=1+2*y by unfold B y;ring]
  exact ⟨coeffs.add_mem coeffs.one_mem (coeffs.mul_mem (ofNat_mem coeffs 2) hy),
    unit_near (fun i=>by simp) hy⟩

theorem Centre.tangent (h:Centre c) :
    ∃ t:D,t∈coeffs ∧ (∀ i,‖t i‖=1) ∧ A c*t=B c*step 1 t := by
  obtain ⟨ha,hA⟩ := h.left
  obtain ⟨hb,hB⟩ := h.right
  let a := (B c)⁻¹*A c
  have he : a∈coeffs := coeffs.mul_mem (inverse hb hB) ha
  have hu : ∀i, ‖a i‖=1 := by
    intro i
    change ‖(B c i)⁻¹*A c i‖=1
    rw [norm_mul,norm_inv,hB,hA,inv_one,mul_one]
  obtain ⟨t,ht,hs,h0⟩ := lang he coeffs.zero_mem hu
  rw [add_zero] at hs
  refine ⟨t,ht,fun i => (all_norm ht i 0).trans (h0 rfl),?_⟩
  rw [hs]
  ext i
  have hn : B c i ≠ 0 := norm_ne_zero_iff.mp (by rw [hB];norm_num)
  change A c i*t i = B c i *((B c i)⁻¹*A c i*t i)
  rw [mul_assoc ((B c i)⁻¹),mul_inv_cancel_left₀ hn]

end DotsCurve.Center.Receiver.CM.Tate.Wire
#print axioms DotsCurve.Center.Receiver.CM.Tate.Wire.centre
#print axioms DotsCurve.Center.Receiver.CM.Tate.Wire.Centre.tangent

end


/-! The divided defect of every unramified polynomial jet is integral.
This proves the digit gain needed to solve every higher coefficient. -/
set_option maxHeartbeats 1500000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate.Wire
open scoped Classical Topology
open IsUltrametricDist Filter
local notation "K₂" => ℂ_[2]
local notation "D" => ℤ → K₂

open Polynomial hiding coeffs
local notation "Poly" => Polynomial D

def intPoly : Subring Poly where
  carrier := {p | ∀ i, p.coeff i ∈ coeffs}
  zero_mem' := by intro i;rw [coeff_zero];exact coeffs.zero_mem
  one_mem' := by
    intro i
    rw [coeff_one]
    split
    · exact coeffs.one_mem
    · exact coeffs.zero_mem
  neg_mem' := by
    intro p hp i
    rw [coeff_neg];exact coeffs.neg_mem (hp i)
  add_mem' := by
    intro p q hp hq i
    rw [coeff_add];exact coeffs.add_mem (hp i) (hq i)
  mul_mem' := by
    intro p q hp hq i
    rw [coeff_mul]
    exact coeffs.sum_mem (fun j _=>coeffs.mul_mem (hp _) (hq _))

theorem mem_poly {p:Poly} : p∈intPoly ↔ ∀ i, p.coeff i∈coeffs := Iff.rfl

theorem C_int {a:D} (h:a∈coeffs) : C a∈intPoly := by
  apply mem_poly.mpr
  intro n;rw [coeff_C]
  split
  · exact h
  · exact coeffs.zero_mem

theorem X_int : (X:Poly)∈intPoly := by
  apply mem_poly.mpr
  intro n;rw [coeff_X]
  split
  · exact coeffs.one_mem
  · exact coeffs.zero_mem

def φ : Poly →+* Poly :=
  eval₂RingHom (C.comp (step 1)) (2*X+X^2)

@[simp] theorem φ_C (x:D) : φ (C x)=C (step 1 x) := by
  change eval₂ _ _ (C x) = _
  rw [eval₂_C];rfl

@[simp] theorem φ_X : φ X=2*X+X^2 := by
  change eval₂ _ _ X = _
  rw [eval₂_X]

private def acceptable : Subring Poly where
  carrier := {p | p∈intPoly ∧ φ p∈intPoly ∧
    ∃ q:Poly,q∈intPoly ∧ p^2-φ p=2*q}
  zero_mem' := by
    refine ⟨intPoly.zero_mem,by rw [map_zero];exact intPoly.zero_mem,0,intPoly.zero_mem,?_⟩
    rw [map_zero];ring
  one_mem' := by
    refine ⟨intPoly.one_mem,by rw [map_one];exact intPoly.one_mem,0,intPoly.zero_mem,?_⟩
    rw [map_one];ring
  neg_mem' := by
    rintro p ⟨hp,hf,q,hq,e⟩
    refine ⟨intPoly.neg_mem hp,by rw [map_neg];exact intPoly.neg_mem hf,
      q+φ p,intPoly.add_mem hq hf,?_⟩
    rw [map_neg];linear_combination e
  add_mem' := by
    rintro p q ⟨hp,hf,x,hx,e⟩ ⟨hq,hg,y,hy,f⟩
    refine ⟨intPoly.add_mem hp hq,by rw [map_add];exact intPoly.add_mem hf hg,
      x+y+p*q,intPoly.add_mem (intPoly.add_mem hx hy) (intPoly.mul_mem hp hq),?_⟩
    rw [map_add];linear_combination e+f
  mul_mem' := by
    rintro p q ⟨hp,hf,x,hx,e⟩ ⟨hq,hg,y,hy,f⟩
    refine ⟨intPoly.mul_mem hp hq,by rw [map_mul];exact intPoly.mul_mem hf hg,
      x*q^2+φ p*y,intPoly.add_mem (intPoly.mul_mem hx (intPoly.pow_mem hq _))
        (intPoly.mul_mem hf hy),?_⟩
    rw [map_mul];linear_combination q^2*e+φ p*f

private theorem C_ok {x:D} (h:x∈coeffs) : C x∈acceptable := by
  refine ⟨C_int h,by rw [φ_C];exact C_int (shift 1 h),
    -(C (delta x)),intPoly.neg_mem (C_int (deriv h)),?_⟩
  have he := congrArg (C: D→+*Poly) (two_delta x)
  rw [map_mul,map_ofNat,map_sub,map_pow] at he
  rw [φ_C]
  linear_combination he

private theorem X_ok : (X:Poly)∈acceptable := by
  refine ⟨X_int,?_, -X,intPoly.neg_mem X_int,?_⟩
  · rw [φ_X]
    exact intPoly.add_mem (intPoly.mul_mem (ofNat_mem intPoly 2) X_int) (intPoly.pow_mem X_int _)
  rw [φ_X];ring

def defect (P:Poly) : Poly := P^2-φ P*(1+(48+4096*φ P)*P)

theorem phi_integral {P:Poly} (h:P∈intPoly) :
    φ P∈intPoly ∧ ∃ Q:Poly,Q∈intPoly ∧ defect P=2*Q := by
  have hp : P∈acceptable := by
    rw [P.as_sum_range_C_mul_X_pow]
    exact acceptable.sum_mem (fun i _=>
      acceptable.mul_mem (C_ok (mem_poly.mp h _)) (acceptable.pow_mem X_ok _))
  obtain ⟨_,he,Q,hq,e⟩ := hp
  refine ⟨he,Q-φ P*(24+2048*φ P)*P,?_,?_⟩
  · exact intPoly.sub_mem hq (intPoly.mul_mem (intPoly.mul_mem he (intPoly.add_mem
      (ofNat_mem intPoly 24) (intPoly.mul_mem (ofNat_mem intPoly 2048) he))) h)
  unfold defect
  linear_combination e

theorem gain {P:Poly} (h:P∈intPoly) (n:ℕ) :
    ∃ x:D,x∈coeffs ∧ (defect P).coeff n = 2*x := by
  obtain ⟨_,Q,hq,e⟩ := phi_integral h
  refine ⟨_,mem_poly.mp hq n,?_⟩
  rw [e,show (2:Poly)=C 2 by rw [map_ofNat],coeff_C_mul]

end DotsCurve.Center.Receiver.CM.Tate.Wire
#print axioms DotsCurve.Center.Receiver.CM.Tate.Wire.gain

end

set_option maxHeartbeats 1500000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate.Wire
open scoped Classical Topology
open IsUltrametricDist Filter
local notation "K₂" => ℂ_[2]
local notation "D" => ℤ → K₂

open Polynomial hiding coeffs
local notation "Poly" => Polynomial D

private theorem increment {R:Type} [CommRing R] (p q c d x y t:R)
    (ht:t^2=0) (hp:(p-c)*t=0) (hq:(q-d)*t=0) :
    (p+x*t)^2-(q+y*t)*(1+(48+4096*(q+y*t))*(p+x*t)) =
      p^2-q*(1+(48+4096*q)*p) +
        ((2*c-48*d-4096*d^2)*x-(1+48*c+8192*c*d)*y)*t := by
  linear_combination (x^2-48*x*y-8192*q*x*y-4096*p*y^2-4096*x*y^2*t)*ht +
    (2*x-48*y-8192*q*y)*hp + (-48*x-4096*(q+d)*x-8192*c*y)*hq

def correction (c e:D) (n:ℕ) : D := 2*(A c)*e-B c*2^n*step 1 e

private theorem image {R:Type} [CommRing R] (π:Poly→+*R) {n:ℕ}
    (hn:1≤n) (hz:π X^(n+1)=0)
    {P:Poly} {c:D} (hc:P.coeff 0=c) (e:D) :
    π (defect (P+C e*X^n)) =
      π (defect P+C (correction c e n)*X^n) := by
  let t := π X^n
  have ht : t^2=0 := by
    rw [show t^2=π X^(n+1)*π X^(n-1) by
      unfold t;rw [←pow_mul,←pow_add];congr 1;omega,hz,zero_mul]
  have hkill (U:Poly) (hu:X∣U) : π U*t=0 := by
    obtain ⟨u,rfl⟩ := hu
    unfold t
    rw [map_mul,mul_right_comm,←pow_succ',hz,zero_mul]
  have hdiv : (X:Poly)∣P-C c := X_dvd_iff.mpr (by rw [coeff_sub,hc,coeff_C];simp)
  have hp : (π P-π (C c))*t=0 := by rw [←map_sub];exact hkill _ hdiv
  have hq : (π (φ P)-π (C (step 1 c)))*t=0 := by
    rw [←map_sub,←φ_C,←map_sub]
    have hx : (X:Poly)∣φ X := by
      rw [φ_X]
      exact dvd_add (dvd_mul_left _ _) (dvd_pow_self _ (by decide))
    exact hkill _ (dvd_trans hx (map_dvd φ hdiv))
  have h₀ : ((2+π X)^n-2^n)*t=0 := by
    obtain ⟨u,hu⟩ := sub_dvd_pow_sub_pow (2+π X) (2:R) n
    rw [hu,add_sub_cancel_left,mul_right_comm,show π X*t=0 by
      unfold t;rw [←pow_succ',hz],zero_mul]
  have hφ : π (φ (C e*X^n)) = π (C (step 1 e))*2^n*t := by
    rw [map_mul,map_pow,φ_X,φ_C,map_mul,map_pow,map_add,map_mul,map_pow,map_ofNat]
    rw [show 2*π X+π X^2=(2+π X)*π X by ring,mul_pow]
    change π (C (step 1 e))*((2+π X)^n*t)=_
    rw [sub_mul,sub_eq_zero] at h₀
    rw [h₀,mul_assoc]
  have he : π (C (correction c e n)) =
      (2*π (C c)-48*π (C (step 1 c))-4096*π (C (step 1 c))^2)*π (C e) -
      (1+48*π (C c)+8192*π (C c)*π (C (step 1 c)))*(π (C (step 1 e))*2^n) := by
    simp only [correction,A,B,map_add,map_mul,map_sub,map_one,map_ofNat,map_pow]
    ring
  have h₁ : π (C e*X^n) = π (C e)*t := by simp only [map_mul,map_pow,t]
  unfold defect
  simp only [map_sub,map_pow,map_add,map_mul,map_one,map_ofNat] at hφ h₁ ⊢
  rw [hφ,h₁,he]
  exact increment _ _ _ _ _ _ t ht hp hq

theorem variational {n:ℕ} (hn:1≤n) {P:Poly} {c:D}
    (hc:P.coeff 0=c) (e:D) (i:ℕ) (hi:i≤n) :
    (defect (P+C e*X^n)).coeff i =
      (defect P).coeff i + if i=n then correction c e n else 0 := by
  let I : Ideal Poly := Ideal.span {X^(n+1)}
  let π : Poly →+* (Poly ⧸ I) := Ideal.Quotient.mk I
  have hz : π X^(n+1)=0 := by
    rw [←map_pow];exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have he := image (R:=Poly ⧸ I) π (n:=n) hn hz hc e
  rw [←sub_eq_zero,←map_sub] at he
  have hdiv := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he)
  have ho := X_pow_dvd_iff.mp hdiv i (by omega)
  rw [coeff_sub,coeff_add,coeff_C_mul_X_pow] at ho
  exact sub_eq_zero.mp ho

structure Jet (c t:D) (P:Poly) (n:ℕ) : Prop where
  good : P∈intPoly
  apex : P.coeff 0=c
  unit : P.coeff 1=t
  order : X^n∣defect P

variable {c t:D}

theorem Centre.base (hc:Centre c) (ht:t∈coeffs) (hs:A c*t=B c*step 1 t) :
    Jet c t (C c+C t*X) 2 := by
  refine ⟨intPoly.add_mem (C_int hc.good) (intPoly.mul_mem (C_int ht) X_int),
    by simp,by simp,?_⟩
  have he : defect (C c)=0 := by
    have hh := congrArg (C:D→+*Poly) hc.law
    simp only [map_pow,map_mul,map_add,map_one,map_ofNat] at hh
    rw [defect,φ_C,hh,sub_self]
  have h₀ : correction c t 1 = 0 := by
    rw [correction,pow_one]
    linear_combination 2*hs
  rw [X_pow_dvd_iff]
  intro i hi
  have hh := variational (n:=1) le_rfl (P:=C c) (c:=c) (by simp) t i (by omega)
  simpa only [pow_one,he,coeff_zero,h₀,ite_self,zero_add] using hh

theorem Centre.fix (hc:Centre c) {n:ℕ} (hn:2≤n) {P:Poly} (hp:P∈intPoly) :
    ∃ e:D,e∈coeffs ∧ (defect P).coeff n+correction c e n=0 := by
  obtain ⟨z,hz,he⟩ := gain hp n
  let b := -(2^(n-1)*B c)
  have hb : b∈coeffs := coeffs.neg_mem (coeffs.mul_mem
    (coeffs.pow_mem (ofNat_mem coeffs 2) _) hc.right.1)
  have h₀ (i:ℤ) : ‖b i‖≤1/2 := by
    unfold b;rw [Pi.neg_apply,norm_neg]
    exact (thin hc.right.1 (n-1) i).trans (by
      simpa only [pow_one] using pow_le_pow_of_le_one
        (by norm_num : (0:ℝ)≤1/2) (by norm_num) (show 1 ≤ n-1 by omega))
  obtain ⟨e,h,eq⟩ := inhomogeneous hc.left.1 hb hc.left.2 h₀ (coeffs.neg_mem hz)
  refine ⟨e,h,?_⟩
  rw [he,correction,show (2:D)^n=2^(n-1)*2 by rw [←pow_succ,Nat.sub_add_cancel (by omega)]]
  unfold linear b at eq
  linear_combination 2*eq

theorem Jet.next {n:ℕ} (hc:Centre c) (hn:2≤n)
    {P:Poly} (hp:Jet c t P n) :
    ∃ e:D,e∈coeffs ∧ Jet c t (P+C e*X^n) (n+1) := by
  obtain ⟨e,he,h⟩ := hc.fix hn hp.good
  refine ⟨e,he,intPoly.add_mem hp.good
    (intPoly.mul_mem (C_int he) (intPoly.pow_mem X_int _)),?_,?_,?_⟩
  · rw [coeff_add,hp.apex,coeff_C_mul_X_pow,ite_eq_right (by omega),add_zero]
  · rw [coeff_add,hp.unit,coeff_C_mul_X_pow,ite_eq_right (by omega),add_zero]
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [variational (by omega) hp.apex _ i (by omega)]
  split
  · subst i;exact h
  rw [X_pow_dvd_iff.mp hp.order i (by omega),add_zero]

end DotsCurve.Center.Receiver.CM.Tate.Wire
#print axioms DotsCurve.Center.Receiver.CM.Tate.Wire.Centre.base
#print axioms DotsCurve.Center.Receiver.CM.Tate.Wire.Jet.next
