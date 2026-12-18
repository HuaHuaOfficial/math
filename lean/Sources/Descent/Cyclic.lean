import ReceiverLattice

/-! The CM isogeny on actual additive complex tori, with its exact
cyclic kernel, for each CP140 sample and each tested level. -/

noncomputable section
namespace DotsCurve.Center.Receiver.CM
open AstraSelmer
open scoped Classical

variable {p N : ℕ}
namespace Form
variable (f : Form p N)

abbrev torus (d : ℕ) := ℂ ⧸ (f.lat d).range

theorem inclusion : (f.lat N).range ≤ (f.lat 1).range := by
  rintro _ ⟨⟨x,y⟩,rfl⟩
  exact ⟨(N*x,y),by simp⟩

def pi : f.torus N →+ f.torus 1 :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id ℂ) f.inclusion

theorem onto : Function.Surjective f.pi := by
  intro x
  exact QuotientAddGroup.induction_on x (fun z => ⟨QuotientAddGroup.mk z,rfl⟩)

def axis : ℤ →+ f.torus N :=
  (QuotientAddGroup.mk' (f.lat N).range).comp (Int.castAddHom ℂ)

theorem axis_iff [Fact p.Prime] (a : ℤ) :
    f.axis a = 0 ↔ (N:ℤ) ∣ a := by
  change ((a:ℂ):f.torus N) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨⟨x,y⟩,h⟩
    have eq : f.lat 1 (N*x,y) = f.lat 1 (a,0) := by
      simpa using h
    exact ⟨x,(congrArg Prod.fst (f.lat_injective Nat.one_pos eq)).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨(x,0),by simp⟩

def kernelMap [Fact p.Prime] : ZMod N →+ f.torus N :=
  ZMod.lift N ⟨f.axis,(f.axis_iff N).mpr (dvd_refl _)⟩

@[simp] theorem kernelMap_int [Fact p.Prime] (a : ℤ) :
    f.kernelMap a = ((a:ℂ):f.torus N) :=
  ZMod.lift_coe _ _ _

theorem kernelMap_injective [Fact p.Prime] : Function.Injective f.kernelMap := by
  apply (ZMod.lift_injective _).mpr
  intro a h
  exact (CharP.intCast_eq_zero_iff (ZMod N) N a).mpr ((f.axis_iff a).mp h)

theorem exact_at_source [Fact p.Prime] : f.kernelMap.range = f.pi.ker := by
  ext x
  induction x using QuotientAddGroup.induction_on with
  | _ z =>
    change (∃ a, f.kernelMap a = (z:f.torus N)) ↔ (z : f.torus 1) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨t,rfl⟩ := ZMod.intCast_surjective a
      rw [kernelMap_int,QuotientAddGroup.eq_iff_sub_mem] at ha
      exact sub_sub_cancel (t:ℂ) z ▸
        (f.lat 1).range.sub_mem (show (t:ℂ) ∈ _ from ⟨(t,0),by simp⟩) (f.inclusion ha)
    rintro ⟨⟨a,b⟩,rfl⟩
    refine ⟨(a:ZMod N),?_⟩
    rw [kernelMap_int,QuotientAddGroup.eq_iff_sub_mem]
    exact ⟨(0,-b),by simp⟩

theorem cyclic_kernel [Fact p.Prime] :
    Nonempty (ZMod N ≃+ f.pi.ker) := by
  rw [← f.exact_at_source]
  refine ⟨AddEquiv.ofBijective f.kernelMap.rangeRestrict ⟨?_,?_⟩⟩
  · exact fun _ _ h => f.kernelMap_injective (congrArg Subtype.val h)
  · rintro ⟨_,a,rfl⟩
    exact ⟨a,rfl⟩

end Form

/-- Primitive CM datum at the chosen level over the *same* selected
quadratic discriminant; neither a modular-curve map nor a point on
the arithmetic elliptic curve is postulated or inferred here. -/
theorem sample_cm {K : ℕ} {ε m : ℚ} (s : Sample K ε m) (hn : 0 < N) (T : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (χ : Quad ℚ) (f : Form p N),
      CompanionData (T+4*N) m p χ ∧ 0 < f.tau.im ∧
      (∀ d : ℕ, d ∣ N → ∀ z : ℂ, f.Mult d z ↔ z ∈ (f.lat 1).range) ∧
      Function.Surjective f.pi ∧ Nonempty (ZMod N ≃+ f.pi.ker) := by
  obtain ⟨p,hp,χ,h,⟨f⟩⟩ := sample_form s hn T
  exact ⟨p,hp,χ,f,h,f.tau_upper,fun _ hd => f.multiplier hd,f.onto,f.cyclic_kernel⟩

end DotsCurve.Center.Receiver.CM
#print axioms DotsCurve.Center.Receiver.CM.Form.kernelMap_injective
#print axioms DotsCurve.Center.Receiver.CM.Form.exact_at_source
#print axioms DotsCurve.Center.Receiver.CM.Form.cyclic_kernel
#print axioms DotsCurve.Center.Receiver.CM.sample_cm