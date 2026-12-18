import ReceiverDuoCusp

/-! All translations are summed before passing to characteristic r.
The integer alias rule avoids any descent hypothesis on Fourier coefficients. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 280000
namespace DotsCurve.Center.Receiver.CM.QSeries.Ferry
open scoped MatrixGroups Topology Classical
open UpperHalfPlane Filter Function ModularForm EisensteinSeries Wheel Finset
local notation "Δ" => ModularForm.discriminant
local notation "CP" => PowerSeries ℂ
local notation "IP" => PowerSeries ℤ
local notation "𝕢" => Periodic.qParam
variable {r:ℕ} [hr:Fact r.Prime]

def aliasZ (r k:ℕ) (A:IP) : IP:=
  PowerSeries.mk fun n=>if r∣k+n then r*A.coeff n else 0

theorem sum_val (u:ℕ→ℂ) : (∑i:ZMod r,u i.val)=∑n∈range r,u n:=by
  refine sum_bij (fun i _=>i.val) (fun i _=>mem_range.mpr i.val_lt) ?_ ?_ (fun i _=>rfl)
  · intro i _ j _ he
    exact ZMod.val_injective r he
  intro j hj
  exact ⟨(j:ZMod r),mem_univ _,by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hj)]⟩

theorem aliasZ_spec (k:ℕ) (A:IP):
    (∑i:ZMod r,PowerSeries.C ((ξ r^i.val)^k)*PowerSeries.rescale (ξ r^i.val) (cx A))=
    cx (aliasZ r k A):=by
  ext n
  have rot (i:ZMod r): (ξ r^i.val)^k*(ξ r^i.val)^n=(ξ r^(k+n))^i.val:=by
    rw [←pow_add,←pow_mul,mul_comm,pow_mul]
  simp only [map_sum,PowerSeries.coeff_C_mul,PowerSeries.coeff_rescale,←mul_assoc,
    rot,←sum_mul,cx,PowerSeries.coeff_map,aliasZ,PowerSeries.coeff_mk]
  rw [sum_val (fun i=>(ξ r^(k+n))^i)]
  by_cases h : r∣k+n
  · rw [ite_eq_left h,(primitive.pow_eq_one_iff_dvd _).mpr h]
    simp
  rw [ite_eq_right h,map_zero,(primitive.pow_of_coprime _ (hr.out.coprime_iff_not_dvd.mpr h).symm).geom_sum_eq_zero
    hr.out.one_lt,zero_mul]

theorem translated {f:ℍ→ℂ} {A:IP} (h:Over f (cx A)) (k:ℕ):
    Over (∑i:ZMod r,(fun _:ℍ=>(ξ r^i.val)^k)*(f ∘ shift i)) (cx (aliasZ r k A)):=by
  rw [←aliasZ_spec]
  exact Over.sum _ _ _ fun i=>(Over.const _).mul (h.spin i)

def recess (r n:ℕ):ℕ:=r*n-n

theorem close (n:ℕ) (i:ZMod r): (ξ r^i.val)^(recess r n) * (ξ r^i.val)^n=1:=by
  have he:n≤r*n:=Nat.le_mul_of_pos_left _ hr.out.pos
  rw [←pow_add,recess,Nat.sub_add_cancel he,pow_mul,←pow_mul (ξ r) i.val r,mul_comm i.val r,pow_mul,
    primitive.pow_eq_one,one_pow,one_pow]

def jump (r:ℕ) [Fact r.Prime] (i:Option (ZMod r)) (z:ℍ):ℂ:=
  Δ z/strand (r:=r) (CuspForm.discriminant:ModularForm 𝒮ℒ 12) i z*(r:ℂ)^12

def column (r k a:ℕ) [Fact r.Prime] (i:Option (ZMod r)) (z:ℍ):ℂ:=
  jump r i z^k*J (tile r i z)^a

def trace (r k a:ℕ) [Fact r.Prime] : ℍ→ℂ:=∑i,column r k a i

def pole (r k a:ℕ) : ℕ:=(r-1)*k+r*a

theorem jump_south (z:ℍ):jump r none z=Δ z/Δ (tile r none z):=by
  have hr₀:(r:ℂ)≠0:=Nat.cast_ne_zero.mpr hr.out.ne_zero
  unfold jump strand
  rw [ite_eq_left rfl]
  change Δ z/((r:ℂ)^12*Δ (tile r none z))*(r:ℂ)^12=Δ z/Δ (tile r none z)
  field_simp

theorem jump_north (i:ZMod r) (z:ℍ):jump r (some i) z=
    Δ z/Δ (tile r (some i) z)*(r:ℂ)^12:=by
  rw [jump,strand_some]; rfl

theorem south_column (k a:ℕ):
    x^(pole r k a) * column r k a none =
    (rawD * (rawE ∘ tile r none))^k * ((x*J) ∘ tile r none)^a:=by
  funext z
  simp only [Pi.mul_apply,Pi.pow_apply,column,Function.comp_apply,jump_south,pole,pow_add,pow_mul,
    rawD,rawE,x_south]
  have hh:x z^(r-1)*(Δ z/Δ (tile r none z))=(Δ z/x z)*(x z^r/Δ (tile r none z)):=by
    rw [show x z ^ r=x z^(r-1)*x z by rw [←pow_succ,Nat.sub_add_cancel hr.out.pos]]
    field_simp [x_ne,discriminant_ne_zero]
  rw [mul_mul_mul_comm,←mul_pow _ _ k,hh,←mul_pow _ _ a]

def signal (r k a:ℕ) [Fact r.Prime]:IP:=
  (dSeries*stretch r eSeries)^k * stretch r jSeries^a

theorem south_series (k a:ℕ) : Over (x^(r*pole r k a) * (column r k a none ∘ tile r none))
    (cx (stretch r (signal r k a))):=by
  have he:Over (x^(pole r k a) * column r k a none) (cx (signal r k a)):=by
    rw [south_column,signal,map_mul,map_pow,map_pow,map_mul]
    exact ((dOver.mul eOver.raise).pow _).mul (jOver.raise.pow _)
  have hf:=he.raise (r:=r)
  rw [show (x ^ pole r k a * column r k a none) ∘ tile r none=
      x^(r*pole r k a) * (column r k a none ∘ tile r none) by
      funext z; simp only [Function.comp_apply,Pi.mul_apply,Pi.pow_apply,x_south,pow_mul]] at hf
  exact hf

theorem north_column (k a:ℕ) (hn:k+a≤r*k) (i:ZMod r):
    column r k a (some i) ∘ tile r none =
      (fun _:ℍ=>(r:ℂ)^(12*k)) * ((x^(r*k-(k+a))) * (rawD ∘ tile r none)^k) *
        ((fun _:ℍ=>(ξ r^i.val)^(recess r (k+a))) * ((rawE^k*(x*J)^a) ∘ shift i)):=by
  funext z
  simp only [Pi.mul_apply,Pi.pow_apply,Function.comp_apply,column,jump_north,rawD,rawE,x_south]
  change (Δ (tile r none z) / Δ (shift i z) * (r:ℂ)^12)^k * J (shift i z)^a=_
  rw [x_shift]
  have he:=close (k+a) i
  have hf:x z^(r*k-(k+a)) * (x z)^(k+a) = (x z^r)^k:=by
    rw [←pow_add,Nat.sub_add_cancel hn,pow_mul]
  rw [pow_add] at he hf
  symm
  refine Eq.trans (b:=(Δ (tile r none z)/Δ (shift i z)*(r:ℂ)^12)^k*J (shift i z)^a*
    ((ξ r^i.val)^(recess r (k+a))*((ξ r^i.val)^k*(ξ r^i.val)^a))*
    ((x z^(r*k-(k+a))*(x z^k*x z^a))/(x z^r)^k)) ?_ ?_
  · simp only [pow_mul,div_pow,mul_pow]
    ring
  rw [he,hf,div_self (pow_ne_zero _ (pow_ne_zero _ (x_ne z))),mul_one,mul_one]

theorem north_series (k a:ℕ) (hk:0<k) (hn:k+a≤r*k):
    ∃Y:IP,Over (∑i:ZMod r,column r k a (some i) ∘ tile r none)
      (cx ((r:IP)*Y)):=by
  let l:=recess r (k+a)
  let u:ℍ→ℂ:=rawE^k*(x*J)^a
  let A:=eSeries^k*jSeries^a
  have hu:Over u (cx A):=by
    rw [show cx A=cx eSeries^k*cx jSeries^a by simp only [A,map_mul,map_pow]]
    exact (eOver.pow _).mul (jOver.pow _)
  have hs:=translated (r:=r) hu l
  let y:IP:=PowerSeries.X^(r*k-(k+a)) * (stretch r dSeries)^k * aliasZ r l A
  refine ⟨(r:IP)^(12*k-1)*y,?_⟩
  have ht:Over (x ^ (r*k-(k+a))) (cx (PowerSeries.X^(r*k-(k+a)))):=by
    rw [map_pow,show cx PowerSeries.X=PowerSeries.X from PowerSeries.map_X _]
    exact Over.power_x.pow _
  have hr₀:Over (fun _:ℍ=>(r:ℂ)^(12*k)) (cx ((r:IP)^(12*k))):=by
    simpa only [map_pow,map_natCast] using (Over.const ((r:ℂ)^(12*k)))
  have eqr:(r:IP)*((r:IP)^(12*k-1)*y)=(r:IP)^(12*k)*
    (PowerSeries.X^(r*k-(k+a))*(stretch r dSeries)^k)*aliasZ r l A:=by
    rw [←mul_assoc,←pow_succ',Nat.sub_add_cancel (by omega : 1≤12*k),mul_assoc]
  rw [eqr,map_mul,map_mul,map_mul,map_pow cx (stretch r dSeries)]
  simp_rw [north_column k a hn]
  rw [←mul_sum]
  exact (hr₀.mul (ht.mul (dOver.raise.pow k))).mul hs

theorem trace_series (k a:ℕ) (hk:0<k) (ha:a≤1):
    ∃Y:IP,Over (x^(r*pole r k a)*(trace r k a ∘ tile r none))
      (cx (stretch r (signal r k a)+(r:IP)*Y)):=by
  have he:2*k≤r*k:=Nat.mul_le_mul_right _ hr.out.two_le
  obtain ⟨Y,hY⟩:=north_series (r:=r) k a hk (by omega)
  refine ⟨PowerSeries.X^(r*pole r k a)*Y,?_⟩
  have htr:trace r k a ∘ tile r none=(column r k a none ∘ tile r none)+
      ∑i:ZMod r,column r k a (some i) ∘ tile r none:=by
    funext z
    simp only [trace,Pi.add_apply,Function.comp_apply,Finset.sum_apply,Fintype.sum_option]
  rw [htr,mul_add,mul_left_comm (r:IP),map_add,map_mul,map_pow,
    show cx PowerSeries.X=PowerSeries.X from PowerSeries.map_X _]
  exact (south_series k a).add ((Over.power_x.pow _).mul hY)

#print axioms aliasZ_spec
#print axioms north_series
#print axioms trace_series
end DotsCurve.Center.Receiver.CM.QSeries.Ferry
end

/-! Extract integral polynomials from an actual level-one section.
Induction is the weight-lowering equivalence by multiplication by Δ,
not an assertion about the ring generated by a guessed modular unit. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 280000
namespace DotsCurve.Center.Receiver.CM.QSeries.Ferry
open scoped MatrixGroups Topology Classical
open UpperHalfPlane Filter Function ModularForm EisensteinSeries Wheel Finset
local notation "Δ" => ModularForm.discriminant
local notation "CP" => PowerSeries ℂ
local notation "IP" => PowerSeries ℤ
local notation "𝕢" => Periodic.qParam
variable {r:ℕ} [hr:Fact r.Prime]

open Polynomial

def Pure (d:ℕ) (f:ℍ→ℂ):Prop:=
  ∃F:ModularForm 𝒮ℒ ((12*d:ℕ):ℤ),∀z:ℍ,F z=Δ z^d*f z

variable {d b:ℕ} {f g:ℍ→ℂ}
theorem Pure.mul (hf:Pure d f) (hg:Pure b g):Pure (d+b) (f*g):=by
  obtain ⟨F,hF⟩:=hf
  obtain ⟨G,hG⟩:=hg
  refine ⟨ModularForm.mcast (by push_cast;ring) (F.mul G),fun z=>?_⟩
  change F z * G z=_
  rw [hF,hG,pow_add,Pi.mul_apply]
  ring

theorem Pure.sub (hf:Pure d f) (hg:Pure d g):Pure d (f-g):=by
  obtain ⟨F,hF⟩:=hf
  obtain ⟨G,hG⟩:=hg
  refine ⟨F-G,fun z=>?_⟩
  change F z - G z=_
  rw [hF,hG,Pi.sub_apply,mul_sub]

theorem pure_J (d:ℕ):Pure d (J^d):=by
  refine ⟨mon d,fun z=>?_⟩
  rw [mon_apply,Pi.pow_apply,←mul_pow,J,mul_div_cancel₀ (E₄ z^3) (discriminant_ne_zero z)]

theorem pure_one (d:ℕ):Pure d 1:=by
  refine ⟨ModularForm.mcast (by push_cast;ring) ((CuspForm.discriminant:ModularForm 𝒮ℒ 12).pow d),
    fun z=>?_⟩
  change ((CuspForm.discriminant:ModularForm 𝒮ℒ 12).pow d) z=Δ z^d*1
  rw [ModularForm.coe_pow,Pi.pow_apply,mul_one]; rfl

theorem Pure.down (hf:Pure (d+1) f):
    ∃(c:ℂ)(g:ℍ→ℂ),Pure d g ∧ f=(fun _=>c)*J^(d+1)+g:=by
  obtain ⟨F,hF⟩:=hf
  obtain ⟨c,G,hG⟩:=step d F
  let g (z:ℍ):=G z/Δ z^d
  refine ⟨c,g,⟨G,fun z=>(mul_div_cancel₀ (G z) (pow_ne_zero d (discriminant_ne_zero z))).symm⟩,?_⟩
  funext z
  apply mul_left_cancel₀ (pow_ne_zero (d+1) (discriminant_ne_zero z))
  rw [←hF,hG,Pi.add_apply,Pi.mul_apply,Pi.pow_apply,J]
  unfold g
  simp only [div_pow,pow_succ _ d]
  field_simp [discriminant_ne_zero]

theorem Pure.base (hf:Pure 0 f): ∃c:ℂ,f=fun _=>c:=by
  obtain ⟨F,hF⟩:=hf
  obtain ⟨c,h⟩:=ModularFormClass.levelOne_weight_zero_const F
  exact ⟨c,funext fun z=>by simpa [hF] using congrFun h z⟩

theorem Pure.chart (hf:Pure d f):
    ∃A:CP,Over (x^(r*d)*(f ∘ tile r none)) A:=by
  obtain ⟨F,hF⟩:=hf
  have h:=((eOver.pow d).mul (Over.of (QAt.full F))).south (r:=r)
  let A:= PowerSeries.expand r hr.out.ne_zero ((cx eSeries)^d*(qExpansion 1 F))
  refine ⟨A,?_⟩
  convert h using 1
  funext z
  simp only [Function.comp_apply,Pi.mul_apply,Pi.pow_apply,hF,rawE,x_south,pow_mul,div_pow]
  rw [←mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ (discriminant_ne_zero _))]

def leading (r d:ℕ) [Fact r.Prime] (c:ℂ) (A:CP):CP:=
  PowerSeries.C c * (cx (stretch r jSeries))^d + PowerSeries.X^r * A

theorem lead_expansion {c:ℂ} {A:CP}
    (he:f=(fun _=>c)*J^(d+1)+g)
    (hA:Over (x^(r*d)*(g ∘ tile r none)) A):
    Over (x^(r*(d+1))*(f ∘ tile r none)) (leading r (d+1) c A):=by
  have h:=((Over.const c).mul ((jOver.raise (r:=r)).pow (d+1))).add
    ((Over.power_x.pow r).mul hA)
  unfold leading
  convert h using 1
  funext z
  simp only [he,Function.comp_apply,Pi.mul_apply,Pi.pow_apply,Pi.add_apply,x_south,
    mul_add,mul_one,pow_add,pow_mul]
  ring

theorem cx_head (b:IP):
    PowerSeries.constantCoeff (PowerSeries.map (Int.castRingHom ℂ) b)=
      ((PowerSeries.constantCoeff b:ℤ):ℂ):=by
  rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply] <;> rfl

theorem leading_value (c:ℂ) (A:CP):
    PowerSeries.constantCoeff (leading r d c A)=c:=by
  simp [leading,cx,stretch,cx_head,jSeries_one,hr.out.ne_zero]

theorem Pure.constant (hf:Pure d f) {A:CP} (he:Over (f ∘ tile r none) A):
    f=fun _=>PowerSeries.constantCoeff A:=by
  induction d generalizing f with
  | zero =>
    obtain ⟨c,rfl⟩:=hf.base
    have h:A=PowerSeries.C c:=he.unique (Over.const _)
    rw [h,PowerSeries.constantCoeff_C]
  | succ d ih =>
    obtain ⟨c,g,hg,eq⟩:=hf.down
    obtain ⟨B,hB⟩:=hg.chart (r:=r)
    have h:=((Over.power_x.pow (r*(d+1))).mul he).unique (lead_expansion eq hB)
    have hc:=congrArg PowerSeries.constantCoeff h
    rw [leading_value,map_mul,map_pow,PowerSeries.constantCoeff_X,zero_pow
      (mul_ne_zero hr.out.ne_zero (Nat.succ_ne_zero _)),zero_mul] at hc
    rw [←hc,show (fun _:ℍ=>(0:ℂ))=(0:ℍ→ℂ) from rfl,zero_mul,zero_add] at eq
    rw [eq] at he ⊢
    exact ih hg he

theorem divided_lead {c:ℂ} {A:CP} {a:IP} {l:ℤ}
    (he:cx (PowerSeries.C l * a)=leading r d c A) :
    ∃z:ℤ, ∃b:IP,c=(l:ℂ)*z ∧ A=cx (PowerSeries.C l * b):=by
  let z:=PowerSeries.constantCoeff a
  have hc:=congrArg PowerSeries.constantCoeff he
  rw [leading_value] at hc
  have hc':c=(l:ℂ)*z:=by simpa [cx,cx_head,z] using hc.symm
  let B:=a-PowerSeries.C z*(stretch r jSeries)^d
  have hB:cx (PowerSeries.C l * B)=A*PowerSeries.X^r:=by
    unfold B
    rw [mul_sub,map_sub,he,leading,hc',map_mul (PowerSeries.C:ℂ→+*CP)]
    simp only [map_mul,map_pow]
    simp only [cx,PowerSeries.map_C,show algebraMap ℤ ℂ l=(l:ℂ) by simp,
      show algebraMap ℤ ℂ z=(z:ℂ) by simp]
    ring
  refine ⟨z,PowerSeries.mk fun n=>B.coeff (n+r),hc',?_⟩
  ext n
  have h:=congrArg (PowerSeries.coeff (n+r)) hB
  rw [PowerSeries.coeff_mul_X_pow] at h
  simpa [cx,PowerSeries.coeff_C_mul] using h.symm

theorem Pure.pull (hf:Pure d f) {a:IP} {l:ℤ}
    (h:Over (x^(r*d)*(f ∘ tile r none)) (cx (PowerSeries.C l * a))) :
    ∃p:ℤ[X],∀z:ℍ,f z=(l:ℂ)*p.eval₂ (algebraMap ℤ ℂ) (J z):=by
  induction d generalizing f a with
  | zero =>
    rw [mul_zero,pow_zero,one_mul] at h
    obtain ⟨c,rfl⟩:=hf.base
    have hc:=congrArg PowerSeries.constantCoeff (h.unique (Over.const c))
    exact ⟨C (PowerSeries.constantCoeff a),fun z=>by rw [eval₂_C];simpa [cx,cx_head] using hc.symm⟩
  | succ d ih =>
    obtain ⟨c,g,hg,eq⟩:=hf.down
    obtain ⟨A,hA⟩:=hg.chart (r:=r)
    obtain ⟨j,b,hj,hb⟩:=divided_lead (h.unique (lead_expansion eq hA))
    rw [hb] at hA
    obtain ⟨p,hp⟩:=ih hg hA
    refine ⟨C j*X^(d+1)+p,fun z=>?_⟩
    rw [eq,Pi.add_apply,Pi.mul_apply,Pi.pow_apply,hp,hj,eval₂_add,eval₂_mul,eval₂_C,
      eval₂_pow,eval₂_X,show algebraMap ℤ ℂ j=(j:ℂ) by simp]
    ring

#print axioms Pure.mul
#print axioms Pure.sub
#print axioms Pure.constant
#print axioms Pure.pull
end DotsCurve.Center.Receiver.CM.QSeries.Ferry
end
