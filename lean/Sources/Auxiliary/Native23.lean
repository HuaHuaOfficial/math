import Plain23
import Conjectures.Erdos.ProgressionsPort.G0123

open CP21Port CP21 OAI.Erdos3
noncomputable section
namespace CP23
set_option autoImplicit false
set_option maxHeartbeats 3000000

abbrev native (r : ℕ) : Family := nativeCyclicFunctions r
theorem native_bounded (r : ℕ) : Bounded (native r) := by
  intro N _ t g hg x
  exact nativeCyclicFunctions_norm hg x

theorem inverse_exists (r : ℕ) (hr : 1 ≤ r) :
    ∃ C : ℕ, 2 ≤ C ∧ Inverse r C (native r) := by
  obtain ⟨C,hc,h⟩ := exists_cyclicNativeInverse_positive r hr
  exact ⟨C,hc,h⟩

theorem native_inverse (r : ℕ) (hr : Need r) :
    Inverse r (exponent r (native r)) (native r) :=
  (exponent_spec (inverse_exists r (need_pos hr))).2

theorem full_native_band (ct : G5.CTSk.Corollary13ii)
    (hb : ∀ r : ℕ, Need r → Band r (exponent r (native r)) (native r)) :
    DotsExact.Full :=
  full_band ct (fun r => exponent r (native r)) native native_inverse hb

theorem full_native (ct : G5.CTSk.Corollary13ii) (hl : LocalInput native) :
    DotsExact.Full :=
  full_local ct native inverse_exists native_bounded hl

theorem five_native (ct : G5.CTSk.Corollary13ii) (hl : LocalInput native) :
    DotsExact.OriginalFive := (full_native ct hl).1

open scoped TensorProduct
attribute [local instance] OAI.Erdos3.NativeCyclicModel.lie OAI.Erdos3.NativeCyclicModel.algebra
  OAI.Erdos3.NativeCyclicModel.topology OAI.Erdos3.NativeCyclicModel.topologicalAdd
  OAI.Erdos3.NativeCyclicModel.continuousSMul OAI.Erdos3.NativeCyclicModel.hausdorff

def B (r : ℕ) := exponent r (native r)

theorem osc_of_nil (h : NilInput B) : OscInput native := by
  intro r hr A
  filter_upwards [h r hr A] with H hh
  intro g hg ho
  obtain ⟨T⟩ := hg
  exact on_orbit hh ho T.test T.norm T.complexity T.eval

theorem full_nil (ct : G5.CTSk.Corollary13ii) (h : NilInput B) :
    DotsExact.Full :=
  full_native ct (osc_local (osc_of_nil h))

theorem five_nil (ct : G5.CTSk.Corollary13ii) (h : NilInput B) :
    DotsExact.OriginalFive := (full_nil ct h).1

theorem full_native_types (ct : G5.CTSk.Corollary13ii) (h : TypeInput native) :
    DotsExact.Full := full_types ct native inverse_exists native_bounded h
#print axioms full_native_types
theorem full_native_plain (ct : G5.CTSk.Corollary13ii) (h : PlainInput native) :
    DotsExact.Full := full_plain ct native inverse_exists native_bounded h

theorem five_native_plain (ct : G5.CTSk.Corollary13ii) (h : PlainInput native) :
    DotsExact.OriginalFive := (full_native_plain ct h).1

#print full_native_plain
#print axioms full_native_plain
#print axioms five_native_plain
#print full_nil
#print axioms full_nil
#print axioms five_nil
#print DotsExact.Full
#print DotsExact.OriginalFive
#print full_native
#print axioms OAI.Erdos3.exists_cyclicNativeInverse_positive
#print axioms native_inverse
#print axioms full_native_band
#print axioms full_native
#print axioms five_native
end CP23



