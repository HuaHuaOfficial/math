import AstraOneData

/-! Each finite digit of the rational transfer is characterized
by odd inertia, complex conjugation and one normalization. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open NumberField AstraFrob AstraRay AstraTate Filter
open scoped Classical Topology

def shave (n : ℕ) : Dyadic →* Digit n :=
  (digits n).toAddMonoidHom.toMultiplicative

theorem shave_cont (n : ℕ) : Continuous (shave n) := by
  suffices h : Continuous (digits n) from h
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_const_nhds.congr'
  filter_upwards [Metric.ball_mem_nhds x (by positivity : 0 < ((2:ℕ):ℝ)^(-(n:ℤ)))] with y hy
  have he := (Metric.mem_ball.mp hy).le
  rw [dist_eq_norm,PadicInt.norm_le_pow_iff_mem_span_pow,←PadicInt.ker_toZModPow,
    RingHom.mem_ker,map_sub,sub_eq_zero] at he
  exact he.symm

theorem shave_one (n : ℕ) :
    shave n (Multiplicative.ofAdd 1)=Multiplicative.ofAdd 1 :=
  congrArg Multiplicative.ofAdd (map_one (digits n))

abbrev low : Dyadic →* Bit := shave 1

namespace OneSide
variable {δ ω : ZI} {d n : ℕ} [hN : (base δ).Normal]
    (A : OneSide δ ω)

def realSet : Set GI := OddInertia ⊤ ∪ {A.c}

theorem real_test : TestAt A.realSet A.g.val := by
  intro φ hφ hu hs
  apply MonoidHom.ext
  exact RootChar.odd_tests_trivial φ hφ
    (fun p hp ho u h => hu u (Or.inl ⟨Subgroup.mem_top _,p,hp,ho,h⟩))
    A.c A.g.val A.i A.z A.i_sq A.z_sq A.ci (hu _ (Or.inr rfl)) A.gz A.gi hs

def realChar (hr : δ^2= -(d:ZI)) : GI →* Dyadic :=
  transfer A.outside A.involution (fun _ h => outside_mul hr A.outside h) A.ψ

theorem realChar_val (hr : δ^2= -(d:ZI)) (x : base δ) :
    A.realChar hr x.val=A.ψ x*A.ψ (adj _ A.c x) :=
  transfer_in _ _ _ _ x.property

theorem realChar_norm (hr : δ^2= -(d:ZI)) :
    A.realChar hr A.g.val=Multiplicative.ofAdd 1 := by
  rw [A.realChar_val,←map_mul,A.norm]

theorem realChar_trivial (hr : δ^2= -(d:ZI)) {g : GI} (h : g ∈ A.realSet) :
    A.realChar hr g=1 := by
  rcases h with ⟨_,p,hp,ho,h⟩|h
  · exact transfer_odd hr A.outside A.involution A.ψ A.kill p hp ho g h
  rw [show g=A.c from h]
  exact transfer_c _ _ _ _

theorem realChar_match (hr : δ^2= -(d:ZI)) (C : GI →* Digit n)
    (hc : Continuous C) (ht : ∀ g ∈ A.realSet, C g=1)
    (hs : C A.g.val=Multiplicative.ofAdd 1) :
    (shave n).comp (A.realChar hr)=C := by
  apply div_eq_one.mp
  apply A.real_test.digit_zero
  · exact ((shave_cont _).comp
      (transfer_continuous _ _ _ _ (base_open δ) A.cont)).div' hc
  · intro g h
    rw [MonoidHom.div_apply,MonoidHom.comp_apply,A.realChar_trivial hr h,map_one,ht g h,div_one]
  rw [MonoidHom.div_apply,MonoidHom.comp_apply,A.realChar_norm,shave_one,hs,div_self']

end OneSide
end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.shave_cont
#print axioms G5.AstraOnePlace.OneSide.realChar_match

