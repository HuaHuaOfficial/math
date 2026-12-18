import DotsCMPulseExact
import DotsCMPulsePaired
import DotsCMPulseCovariance

/-! CP1142–1157. Multiply with the inverse character at the same
clock, in the unprojected integral coefficient ring. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair.Pulse
open Tate Tate.Wire IsUltrametricDist
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical
local notation "K₂" => ℂ_[2]
variable {n h k:ℕ}

variable {a N:ℕ}

def reflect (x:Joint N h→coeffs) : Joint N h→coeffs:=covary id x

def pull (hu:n≤N) (θ:Test n) (η:Test h) : AddChar (Joint N h) K₂ where
  toFun t:=θ (truncate hu t).1*η t.2
  map_zero_eq_one':=by simp [truncate,AddChar.map_zero_eq_one]
  map_add_eq_mul':=by
    intro x y
    simp only [truncate,Prod.fst_add,Prod.snd_add,map_add,AddChar.map_add_eq_mul]
    ring

def line (N:ℕ) (η:Test h) : AddChar (Joint N h) K₂ where
  toFun t:=η t.2
  map_zero_eq_one':=AddChar.map_zero_eq_one _
  map_add_eq_mul':=fun x y=>AddChar.map_add_eq_mul _ x.2 y.2

theorem pull_inv (hu:n≤N) (θ:Test n) (η:Test h) :
    (pull hu θ η)⁻¹=pull hu θ⁻¹ η⁻¹:=by
  ext t
  rw [AddChar.inv_apply]
  change θ (truncate hu (-t)).1*η (-t).2=θ⁻¹ (truncate hu t).1*η⁻¹ t.2
  simp only [truncate,Prod.fst_neg,Prod.snd_neg,map_neg,AddChar.inv_apply]

theorem line_inv (N:ℕ) (η:Test h) : (line N η)⁻¹=line N η⁻¹:=by
  ext t
  rw [AddChar.inv_apply]
  exact (AddChar.inv_apply η t.2).symm

theorem reflect_centre (x:Joint N h→coeffs) (η:Test h) (i:ℤ) :
    centre η (view i ∘ reflect x)=centre η (view i ∘ x)*centre η⁻¹ (view i ∘ x):=by
  have e:=covary_spectrum id (view i ∘ x) (line N η)
  rw [line_inv] at e
  simp only [←covary_map] at e
  exact e

theorem reflect_shell (x:Joint N h→coeffs) (hu:n≤N) (θ:Test n) (η:Test h) (i:ℤ) :
    shell hu θ η (view i ∘ reflect x)=
      shell hu θ η (view i ∘ x)*shell hu θ⁻¹ η⁻¹ (view i ∘ x):=by
  have e:=covary_spectrum id (view i ∘ x) (pull hu θ η)
  rw [pull_inv] at e
  simp only [←covary_map] at e
  exact e

theorem coefficient_inv (c:ℤ_[2]ˣ) (θ:Test n) : coefficient c θ⁻¹=(coefficient c θ)⁻¹:=by
  ext t
  simp only [coefficient,AddChar.inv_apply,AddChar.mulShift_apply,mul_neg]

def phase (c:ℤ_[2]ˣ) (ψ:AddChar (Tate.R n) K₂) (θ:Test n) :=
  Tate.kernel (coefficient c θ) ψ 1

theorem phase_norm (c:ℤ_[2]ˣ) (ψ:AddChar (Tate.R n) K₂) (θ:Test n) :
    ‖phase c ψ θ‖≤1:=by
  unfold phase Tate.kernel
  refine small_full zero_le_one _ (fun u=>?_)
  rw [norm_mul,Tate.char,norm_phase,norm_phase,one_mul]

theorem centre_norm (x:Joint N h→coeffs) (η:Test h) (i:ℤ) :
    ‖centre η (view i ∘ x)‖≤1:=by
  refine small_full zero_le_one _ (fun t=>?_)
  rw [norm_mul,norm_phase,one_mul]
  exact Wire.bound (x t).property i

theorem shell_norm (x:Joint N h→coeffs) (hu:n≤N) (θ:Test n) (η:Test h) (i:ℤ) :
    ‖shell hu θ η (view i ∘ x)‖≤1:=by
  refine small_full zero_le_one _ (fun t=>?_)
  rw [norm_mul,norm_mul,norm_phase,norm_phase,one_mul,one_mul]
  exact Wire.bound (x t).property i

theorem near_pair {x y z w:K₂} (hx:‖x‖≤1) (hy:‖y‖≤1)
    (hu:‖x-z‖≤(1/2:ℝ)^k) (hv:‖y-w‖≤(1/2:ℝ)^k) : ‖x*y-z*w‖≤(1/2:ℝ)^k:=by
  refine Wire.near_mul hx ?_ hu hv
  rw [←sub_add_cancel w y]
  rw [norm_sub_rev] at hv
  exact add_norm_le (hv.trans (pow_le_one₀ (by norm_num) (by norm_num))) hy

theorem phase_pair (c:ℤ_[2]ˣ) {ψ:AddChar (Tate.R n) K₂} {θ:Test n}
    (hn:0<n) (hψ:ψ.IsPrimitive) (ht:θ.IsPrimitive) :
    phase c ψ θ * phase c ψ θ⁻¹=(2:K₂)^(n+2):=by
  rw [phase,phase,coefficient_inv]
  exact gauss_pair hn (coefficient_primitive c ht) hψ

#print axioms reflect_centre
#print axioms reflect_shell
#print axioms coefficient_inv
#print axioms phase_norm
#print axioms centre_norm
#print axioms shell_norm
#print axioms near_pair
#print axioms phase_pair
end DotsCurve.Center.Receiver.CM.AxisPair.Pulse
end

/-! CP1158–1169. Whole finite strips, no norm loss in the concluded
integral array. The clock is allowed to depend on the height. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair.Pulse
open Tate Tate.Wire IsUltrametricDist
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical
local notation "K₂" => ℂ_[2]
variable {n h k:ℕ}

variable {a N:ℕ}

def centralProduct (Z:Test h→K₂) (η:Test h) := Z η * Z η⁻¹
def mixedProduct (Y:∀n,Test n→Test h→K₂) (n:ℕ) (θ:Test n) (η:Test h) :=
  Y n θ η * Y n θ⁻¹ η⁻¹

def Harmonic (a N h:ℕ) (c:ℤ_[2]ˣ) (ψ:∀n,AddChar (Tate.R n) K₂)
    (Z:Test h→K₂) (Y:∀n,Test n→Test h→K₂) : Prop:=
  ∀k:ℕ,∃ X:Joint N h→coeffs,
    (∀η,‖centre η (view 0 ∘ X)-Z η‖≤(1/2:ℝ)^k) ∧
    ∀n,a≤n→∀hn:n≤N,∀(θ:Test n)(η:Test h),θ.IsPrimitive→
      ‖phase c (ψ n) θ * shell hn θ η (view (-(↑(n+2):ℤ)) ∘ X)-Y n θ η‖≤(1/2:ℝ)^k

theorem harmonic_sheet (ha:0<a) {Z:Test h→K₂} {Y:∀n,Test n→Test h→K₂}
    {c:ℤ_[2]ˣ} {ψ:∀n,AddChar (Tate.R n) K₂} (hψ:∀n,(ψ n).IsPrimitive)
    (hz:∃v:M h→ℤ_[2],∀η,centralProduct Z η=test₁ η (incl ∘ v))
    (hy:∀n,a≤n→n≤N→∃v:Joint n h→ℤ_[2],∀θ η,mixedProduct Y n θ η=test₂ θ η (incl ∘ v))
    (hw:Harmonic a N h c ψ Z Y) :
    FiniteSheet a N h (centralProduct Z) (mixedProduct Y):=by
  refine finite_of_wire ha hz hy ?_
  intro k
  obtain ⟨X,hc,hs⟩:=hw k
  refine ⟨reflect X,fun η=>?_,?_⟩
  · rw [reflect_centre,centralProduct]
    exact near_pair (centre_norm X _ _) (centre_norm X _ _) (hc η) (hc η⁻¹)
  intro n hn hu θ η ht
  have h (β:Test n) (γ:Test h) :
      ‖phase c (ψ n) β * shell hu β γ (view (-(↑(n+2):ℤ)) ∘ X)‖≤1:=by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (phase_norm c (ψ n) β)).trans
      (shell_norm X hu β γ _)
  rw [reflect_shell,mixedProduct,←phase_pair c (lt_of_lt_of_le ha hn) (hψ n) ht,
    mul_mul_mul_comm]
  exact near_pair (h θ η) (h θ⁻¹ η⁻¹) (hs n hn hu θ η ht)
    (hs n hn hu θ⁻¹ η⁻¹ (Ray.backwards ht))

theorem finite_values (ha:0<a) {Z:Test h→K₂} {Y:∀n,Test n→Test h→K₂}
    {c:ℤ_[2]ˣ} {ψ:∀n,AddChar (Tate.R n) K₂} (hψ:∀n,(ψ n).IsPrimitive)
    (hz:∃v:M h→ℤ_[2],∀η,centralProduct Z η=test₁ η (incl ∘ v))
    (hy:∀n,a≤n→n≤N→∃v:Joint n h→ℤ_[2],∀θ η,mixedProduct Y n θ η=test₂ θ η (incl ∘ v))
    (hw:Harmonic a N h c ψ Z Y) :
    ∃C:Joint N h→ℤ_[2],(∀η,centre η (incl ∘ C)=Z η*Z η⁻¹) ∧
      ∀n,a≤n→∀hu:n≤N,∀ (θ:Test n) (η:Test h),θ.IsPrimitive→
        shell hu θ η (incl ∘ C)=
          (Y n θ η / phase c (ψ n) θ) * (Y n θ⁻¹ η⁻¹ / phase c (ψ n) θ⁻¹):=by
  obtain ⟨C,hc,hs⟩:=harmonic_sheet ha hψ hz hy hw
  refine ⟨C,hc,?_⟩
  intro n hn hu θ η ht
  rw [div_mul_div_comm,phase_pair c (lt_of_lt_of_le ha hn) (hψ n) ht,
    eq_div_iff (pow_ne_zero (n+2) (by norm_num : (2:K₂)≠0)),mul_comm]
  exact hs n hn hu θ η ht

#print axioms harmonic_sheet
#print axioms finite_values
end DotsCurve.Center.Receiver.CM.AxisPair.Pulse
end

/-! CP1191–1204. The exact rational-content hypothesis for the product
is checked on the actual centre and lifted labels, not on separately
rotated fields. No factor involving the auxiliary tame order. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair.Pulse
open Tate Tate.Wire Return Return.Landing AstraSelmer G5.AstraFrob DotsCurve.Derivative
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical
local notation "K₂" => ℂ_[2]
variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    {p N n r h:ℕ} [Fact r.Prime] {π π':A→+*ZMod N} {f:Form p N}
    {o:Oriented A f} {e:A→+*ℤ_[2]} {J:Model} {ιc:AA→+*ℂ}
    {R:Reps A N r} {P:Split A r} {z:ClassGroup A→ℤ_[2]}
    {L:(ZMod r)ˣ→*Multiplicative (M h)} {a:ClassGroup A→M h}
    {χ:Quad ℚ} {b:cutGroup χ→*Multiplicative ℤ_[2]}
    {ψ:cutGroup χ→*Multiplicative (M h)}
    {m δ:ℚ} {hm:m≠0} {hl:m≠1} {G:Geom m→+K₂} {l:ℤ}

variable {ι:AA→+*K₂}

def bare0 (o:Oriented A f) (π':A→+*ZMod N) (ιc:AA→+*ℂ) (J:Model)
    (R:Reps A N r) (P:Split A r) (L:(ZMod r)ˣ→*Multiplicative (M h))
    (a:ClassGroup A→M h) (G:Geom m→+K₂) (η:Test h) : K₂:=
  transform (Angle.address L a) (G ∘ Angle.pay ιc J m 1 o π' R P) η

def bare (o:Oriented A f) (π:A→+*ZMod N) (ιc:AA→+*ℂ) (J:Model)
    (R:Reps A N r) (P:Split A r) (L:(ZMod r)ˣ→*Multiplicative (M h))
    (a:ClassGroup A→M h) (z:ClassGroup A→ℤ_[2]) (G:Geom m→+K₂)
    (D:Fibre e o n) (θ:Test n) (η:Test h) : K₂:=
  transform (Angle.coord₂ L a z) (G ∘ Angle.raised ιc J m 1 o π R P D) (duplex θ η)

theorem bare0_rational (T:Angle.Table o π π' ιc e R P hm hl J l z b L a ψ)
    (hc:Ray.Calibrated ι δ G) (hχ:Cuts (-(p:ℚ)) χ)
    (hs:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ))))
    (hb:∀j, ‖Tube.tag ι (δ:K₂) (Angle.pay ιc J m 1 o π' R P j)‖≤1) :
    ∃v:M h→ℤ_[2],∀η,centralProduct (bare0 o π' ιc J R P L a G) η=test₁ η (incl ∘ v):=by
  exact transform_pair hc (fun g=>⟨_,slide_center T g 1⟩) hχ hs hb

theorem bare_rational (T:Angle.Table o π π' ιc e R P hm hl J l z b L a ψ)
    (hc:Ray.Calibrated ι δ G) (hχ:Cuts (-(p:ℚ)) χ)
    (hs:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ)))) (D:Fibre e o n)
    (hb:∀j, ‖Tube.tag ι (δ:K₂) (Angle.raised ιc J m 1 o π R P D j)‖≤1) :
    ∃v:Joint n h→ℤ_[2],∀θ η,
      bare o π ιc J R P L a z G D θ η * bare o π ιc J R P L a z G D θ⁻¹ η⁻¹ =
        test₂ θ η (incl ∘ v):=by
  obtain ⟨v,hv⟩:=transform_pair hc (fun g=>⟨_,slide_high T D g 1⟩) hχ hs hb
  refine ⟨v,fun θ η=>?_⟩
  have e':=hv (duplex θ η)
  rw [duplex_inv] at e'
  exact e'

theorem bare_sheet {k q:ℕ} {c:ℤ_[2]ˣ} {φ:∀n,AddChar (Tate.R n) K₂}
    (T:Angle.Table o π π' ιc e R P hm hl J l z b L a ψ)
    (hc:Ray.Calibrated ι δ G) (hχ:Cuts (-(p:ℚ)) χ)
    (hs:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ)))) (D:∀n,Fibre e o n)
    (hb:∀j, ‖Tube.tag ι (δ:K₂) (Angle.pay ιc J m 1 o π' R P j)‖≤1)
    (hu:∀n,k≤n→n≤q→∀j, ‖Tube.tag ι (δ:K₂) (Angle.raised ιc J m 1 o π R P (D n) j)‖≤1)
    (hk:0<k) (hφ:∀n,(φ n).IsPrimitive)
    (hw:Harmonic k q h c φ (bare0 o π' ιc J R P L a G)
      (fun n=>bare o π ιc J R P L a z G (D n))) :
    FiniteSheet k q h (centralProduct (bare0 o π' ιc J R P L a G))
      (mixedProduct (fun n=>bare o π ιc J R P L a z G (D n))) :=
  harmonic_sheet hk hφ (bare0_rational T hc hχ hs hb)
    (fun n hn hn'=>bare_rational T hc hχ hs (D n) (hu n hn hn')) hw

#print axioms bare0_rational
#print axioms bare_rational
#print axioms bare_sheet
end DotsCurve.Center.Receiver.CM.AxisPair.Pulse
end