import ReciprocalSums.Diophantine.RelativeGate
import ReciprocalSums.ScalarActions.Slots

/-! Hilbert reciprocity at one quadratic step.  The additive symbol
is defined by the actual binary norm equation used by RelativeGate.
The only local input needed for bilinearity is the index-two
calculation.  The field extension step needs no class-field theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Tower.Binary
open scoped Classical
open Module

variable {K L:Type} [Field K] [Field L] {a b c:K}

theorem prod (h:BinaryNorm a b) (g:BinaryNorm a c) : BinaryNorm a (b*c) := by
  obtain ⟨u,v,rfl⟩:=h
  obtain ⟨w,z,rfl⟩:=g
  exact ⟨u*w+a*v*z,u*z+w*v,by ring⟩

theorem inverse (h:BinaryNorm a b) (hb:b≠0) : BinaryNorm a b⁻¹ := by
  obtain ⟨u,v,h⟩:=h
  exact ⟨u/b,v/b,by field_simp; linear_combination h⟩

theorem sq_right (a:K) (h:IsSquare b) : BinaryNorm a b := by
  obtain ⟨t,rfl⟩:=h
  exact ⟨t,0,by ring⟩

theorem trivial_square (a x:K) : BinaryNorm a (x^2) := ⟨x,0,by ring⟩

theorem unscale (h:BinaryNorm a b) (hb:b≠0) :
    BinaryNorm a (b*c) ↔ BinaryNorm a c := by
  refine ⟨fun w=>?_,prod h⟩
  simpa [← mul_assoc,hb] using prod (inverse h hb) w

variable [CharZero K]

theorem sq_left (ha:a≠0) (h:IsSquare a) (b:K) : BinaryNorm a b := by
  obtain ⟨t,rfl⟩:=h
  have ht:t≠0:=left_ne_zero_of_mul ha
  exact ⟨(b+1)/2,(b-1)/(2*t),by field_simp; ring⟩

theorem swap (hb:b≠0) (h:BinaryNorm a b) : BinaryNorm b a := by
  obtain ⟨x,y,h⟩:=h
  by_cases hy:y=0
  · apply sq_left hb _ a
    exact ⟨x,by rw [←h,hy];ring⟩
  exact ⟨x/y,1/y,by field_simp;linear_combination h⟩

def symbol (a b:K) : ZMod 2 := if BinaryNorm a b then 0 else 1

omit [CharZero K] in
theorem zero_iff : symbol a b=0 ↔ BinaryNorm a b := by
  simp [symbol]

omit [CharZero K] in
theorem one_iff : symbol a b=1 ↔ ¬BinaryNorm a b := by
  simp [symbol]

def IndexTwo (K:Type) [Field K] : Prop :=
  ∀a:K,a≠0 → ¬IsSquare a →
    (∃b:K,b≠0 ∧ ¬BinaryNorm a b) ∧
    ∀b c:K,b≠0 → c≠0 → ¬BinaryNorm a b → ¬BinaryNorm a c → BinaryNorm a (b*c)

structure Rules (s:K→K→ZMod 2) : Prop where
  flip : ∀a b,a≠0 → b≠0 → s a b=s b a
  expand : ∀a b c,a≠0 → b≠0 → c≠0 → s a (b*c)=s a b+s a c
  stein : ∀a b,a≠0 → b≠0 → a+b=1 → s a b=0
  diagonal : ∀a,a≠0 → s a (-a)=0

theorem norm_rules (i:IndexTwo K) : Rules (symbol (K:=K)) := by
  constructor
  · intro a b ha hb
    unfold symbol
    rw [show BinaryNorm a b ↔ BinaryNorm b a from ⟨swap hb,swap ha⟩]
  · intro a b c ha hb hc
    by_cases h:BinaryNorm a b
    · unfold symbol
      rw [unscale h hb,ite_eq_left h,zero_add]
    by_cases g:BinaryNorm a c
    · unfold symbol
      rw [mul_comm b,unscale g hc,ite_eq_left g,add_zero]
    have hns:¬IsSquare a:=fun hh=>h (sq_left ha hh b)
    rw [zero_iff.mpr ((i a ha hns).2 b c hb hc h g),one_iff.mpr h,one_iff.mpr g]
    decide
  · intro a b _ _ h
    exact zero_iff.mpr ⟨1,1,by linear_combination -h⟩
  · intro a _
    exact zero_iff.mpr ⟨0,1,by ring⟩

section Step
variable [Algebra K L] [Algebra.IsQuadraticExtension K L]

omit [CharZero K] in
theorem span (x y:L) (hy:y≠0) (h:∀a:K,algebraMap K L a*y≠x) (z:L) :
    ∃a b:K,algebraMap K L a*x+algebraMap K L b*y=z := by
  have hi:LinearIndependent K ![x,y]:=linearIndependent_fin2.mpr
    ⟨hy,fun a=>by change a • y≠x; rw [Algebra.smul_def];exact h a⟩
  have hs:=hi.span_eq_top_of_card_eq_finrank
    (by rw [Fintype.card_fin,Algebra.IsQuadraticExtension.finrank_eq_two K L])
  rw [Matrix.range_cons_cons_empty] at hs
  simpa only [Algebra.smul_def] using
    (Submodule.mem_span_pair.mp (show z∈Submodule.span K ({x,y}:Set L) by rw [hs];trivial))

/- The defect on a quadratic extension vanishes as soon as it vanishes
on pairs with one coefficient downstairs.  For independent x,y,
expand 1 in the basis x,y and apply the Steinberg relation once. -/
omit [CharZero K] in
theorem ascend {s:L→L→ZMod 2} (hs:Rules s)
    (hp:∀a:K,a≠0→∀y:L,y≠0→s (algebraMap K L a) y=0)
    (x y:L) (hx:x≠0) (hy:y≠0) : s x y=0 := by
  have scale (a:K) (ha:a≠0) (u v:L) (hu:u≠0) (hv:v≠0) :
      s (algebraMap K L a*u) v=s u v := by
    have ha':algebraMap K L a≠0:=by simpa only [ne_eq,map_eq_zero] using ha
    rw [hs.flip _ _ (mul_ne_zero ha' hu) hv,hs.expand _ _ _ hv ha' hu,
      hs.flip _ _ hv ha',hp _ ha _ hv,zero_add,hs.flip _ _ hv hu]
  have right (a:K) (ha:a≠0) (u v:L) (hu:u≠0) (hv:v≠0) :
      s u (algebraMap K L a*v)=s u v := by
    rw [hs.flip _ _ hu (mul_ne_zero (by simpa only [ne_eq,map_eq_zero] using ha) hv),
      scale a ha v u hv hu,hs.flip _ _ hv hu]
  by_cases hd:∃a:K,algebraMap K L a*y=x
  · obtain ⟨a,rfl⟩:=hd
    have ha:a≠0:=by intro h;apply hx;rw [h,map_zero,zero_mul]
    rw [scale a ha y y hy hy,←right (-1) (by simp) y y hy hy,map_neg,map_one,neg_one_mul]
    exact hs.diagonal _ hy
  obtain ⟨a,b,he⟩:=span x y hy (not_exists.mp hd) 1
  by_cases ha:a=0
  · rw [ha,map_zero,zero_mul,zero_add] at he
    have hb:b≠0:=by intro h;rw [h,map_zero,zero_mul] at he;exact zero_ne_one he
    have hy':y=algebraMap K L b⁻¹:=by
      rw [map_inv₀];exact ((mul_eq_one_iff_inv_eq₀ (left_ne_zero_of_mul_eq_one he)).mp he).symm
    rw [hs.flip x y hx hy,hy']
    exact hp _ (inv_ne_zero hb) _ hx
  by_cases hb:b=0
  · rw [hb,map_zero,zero_mul,add_zero] at he
    have hx':x=algebraMap K L a⁻¹:=by
      rw [map_inv₀];exact ((mul_eq_one_iff_inv_eq₀ (left_ne_zero_of_mul_eq_one he)).mp he).symm
    rw [hx']
    exact hp _ (inv_ne_zero ha) _ hy
  have hh:=hs.stein _ _ (mul_ne_zero (show algebraMap K L a≠0 by simpa only [ne_eq,map_eq_zero] using ha) hx)
    (mul_ne_zero (by simpa only [ne_eq,map_eq_zero] using hb) hy) he
  rw [scale _ ha _ _ hx (mul_ne_zero (by simpa only [ne_eq,map_eq_zero] using hb) hy),right _ hb _ _ hx hy] at hh
  exact hh

end Step
end ReciprocalSums.EllipticCurves.Tower.Binary
