import ReciprocalSums.Descent.AtTwo
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.LinearAlgebra.Countable
import Mathlib.NumberTheory.Padics.Complex

/-! A change of place on algebraic CM values. We allow even a full
abstract field embedding of ℂ into ℂ₂. This is *not* a topological
map; only the restrictions to algebraic values will be used. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate
open Cardinal
open scoped Cardinal Classical

theorem extend_embedding {A : Type} [CommRing A] [IsDomain A] [Countable A]
    (i : A →+* ℂ) (e : A →+* ℂ_[2]) (hi : Function.Injective i) (he : Function.Injective e) :
    ∃ σ : ℂ →+* ℂ_[2], ∀ a, σ (i a) = e a := by
  let := i.toAlgebra
  let := e.toAlgebra
  let : Module.IsTorsionFree A ℂ := Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  let : Module.IsTorsionFree A ℂ_[2] := Module.isTorsionFree_iff_algebraMap_injective.mpr he
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis A ℂ
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis A ℂ_[2]
  have hK := continuum_le_cardinal_of_nontriviallyNormedField ℂ_[2]
  have hst : #s ≤ #t := by
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht
      mk_le_aleph0 (aleph0_lt_continuum.trans_le hK)]
    exact (mk_le_of_injective (show Function.Injective (fun x : s => (x:ℂ)) from Subtype.val_injective)).trans (mk_complex.le.trans hK)
  obtain ⟨j⟩ := hst
  have hu := ht.1.comp j j.injective
  let R := Algebra.adjoin A (Set.range (fun x : s => (x:ℂ)))
  let b : R →ₐ[A] ℂ_[2] := (Algebra.adjoin A _).val.comp (hu.aevalEquiv.toAlgHom.comp
    hs.1.aevalEquiv.symm.toAlgHom)
  have hb : Function.Injective b := Subtype.val_injective.comp
    (hu.aevalEquiv.injective.comp hs.1.aevalEquiv.symm.injective)
  let := b.toRingHom.toAlgebra
  let : Module.IsTorsionFree R ℂ_[2] := Module.isTorsionFree_iff_algebraMap_injective.mpr hb
  let : Algebra.IsAlgebraic R ℂ := hs.isAlgebraic
  let σ : ℂ →ₐ[R] ℂ_[2] := IsAlgClosed.lift
  refine ⟨σ.toRingHom,fun a => ?_⟩
  exact (σ.commutes (algebraMap A R a)).trans (b.commutes a)

def incl : ℤ_[2] →+* ℂ_[2] :=
  (algebraMap ℚ_[2] ℂ_[2]).comp (PadicInt.Coe.ringHom (p:=2))

theorem incl_norm (x : ℤ_[2]) : ‖incl x‖ = ‖x‖ :=
  (PadicComplex.norm_extends' 2 (x:ℚ_[2])).trans (PadicInt.norm_coe x)

theorem place {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Fintype (ClassGroup A)] [Module.Finite ℤ A] {p N : ℕ} {π : A →+* ZMod N} {f : Form p N}
    (S : DyadicAt p π) (o : Oriented A f) :
    ∃ σ : ℂ →+* ℂ_[2], ∀ a, σ (o.i a) = incl (S.e a) := by
  let : Countable A := Countable.of_moduleFinite (R:=ℤ)
  have hin : Function.Injective incl :=
    (algebraMap ℚ_[2] ℂ_[2]).injective.comp Subtype.val_injective
  exact extend_embedding o.i (incl.comp S.e) o.inj (hin.comp S.faithful)

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate
