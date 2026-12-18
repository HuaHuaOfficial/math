import DotsCrossKLayer
import DotsShapiro
import DotsIntegralProjectors
import DotsCutField

/-! Integral trace on the quadratic-field Selmer group of the SAME curve.
The 4-torsion test on the cut, not a Legendre local torsion theorem,
controls precision of the primitive. -/
noncomputable section
namespace DotsLift.CrossPrime.Triad
open DotsCurve (byTwo layer)
open DotsCurve.Center AddCommGroup
open AstraSelmer (Γ Quad)
open G5.CTSk
open scoped Classical DotsCurve.Center.System

variable {α β x y : ℚ} {χ : Quad ℚ} {τ : Γ ℚ} {e : ℕ}

def extracted (D : System) (hs : χ τ ≠ 1) : D.HSel χ →+ D.Sel :=
  (D.tr χ).onSel.comp (D.shapiroIso χ hs).symm.toAddMonoidHom

theorem trace_paid (D : System) (h : ∀ x : (D.twist χ).Sel, (2:ℕ) • x = 0)
    (hs : χ τ ≠ 1) (z : D.HSel χ) (hz : extracted D hs z=0) :
    (4:ℕ) • z=0 := by
  let E := (D.shapiroIso χ hs).symm
  have ht : (D.tr χ).onSel (E z)=0 := hz
  apply E.injective
  rw [map_nsmul,map_zero,show (4:ℕ)=2*2 by decide,mul_smul,
    ← D.projectors χ (E z),ht,map_zero,zero_add,←map_nsmul,h,map_zero]

theorem fixed_bound (D : System)
    (hfix : ∀ u : D.A, u+u+(u+u)=0 → (∀ σ : cutGroup χ, D.ρ σ.val u=u) → u+u=0)
    (Q : D.A) (hq : Q ∈ primaryComponent D.A 2)
    (h : ∀ σ : cutGroup χ, D.ρ σ.val Q=Q) : (2:ℕ) • Q=0 := by
  obtain ⟨j,hj⟩ := mem_primaryComponent.mp hq
  clear hq
  induction j generalizing Q with
  | zero => rw [pow_zero,one_smul] at hj; rw [hj,smul_zero]
  | succ j ih =>
    rw [pow_succ,mul_smul] at hj
    have h2 := ih ((2:ℕ) • Q) (fun σ => by rw [map_nsmul,h]) hj
    rw [two_nsmul,two_nsmul] at h2
    exact (two_nsmul Q).trans (hfix Q h2 h)

theorem paid_primitive (D : System)
    (hfix : ∀ u : D.A, u+u+(u+u)=0 → (∀ σ : cutGroup χ, D.ρ σ.val u=u) → u+u=0)
    (Q : D.A) (hq : Q ∈ primaryComponent D.A 2)
    (he : (2:ℕ)^e • D.hdiff χ Q=0) : (2:ℕ)^e • ((2:ℕ) • Q)=0 := by
  rw [smul_comm]
  apply fixed_bound D hfix _ ((primaryComponent D.A 2).nsmul_mem hq _)
  intro σ
  have hh := congrFun he σ.val
  change (2:ℕ)^e • D.hdiff χ Q σ.val = 0 at hh
  rw [D.hdiff_apply,if_pos (show χ σ.val = 1 from σ.property),smul_sub,sub_eq_zero] at hh
  rw [map_nsmul]
  exact hh

theorem class_marks (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β)
    (h8 : Nat.card (Sel α β) = 8)
    (hy : EveryChart α β x y) (hx : ¬SplitChart α β x y)
    (h : ∀ z : ((diagram α β).twist χ).Sel, (2:ℕ) • z=0) (hs : χ τ ≠ 1)
    (hfix : ∀ u : Geom α β, u+u+(u+u)=0 →
      (∀ σ : cutGroup χ, act (stable α β) σ.val u=u) → u+u=0)
    {I : Type} (F : I → (diagram α β).hcycles χ) (he : ∀ i, (2:ℕ)^e • F i=0) :
    ∃ φ : I → Fin (2^e), ∀ i j, φ i=φ j →
      ∃ Q : Geom α β, (2:ℕ)^e • Q=0 ∧
        (diagram α β).hdiff χ Q=(8:ℕ) • ((F i).val-(F j).val) := by
  obtain ⟨hf,hc⟩ := power_control ha hb hab h8 hy hx e
  let D := diagram α β
  let _ := Fintype.ofFinite (layer D.Sel e)
  have hl : Fintype.card (layer D.Sel e) ≤ 2^e := by
    simpa only [Nat.card_eq_fintype_card] using hc
  let f : layer D.Sel e ↪ Fin (2^e) :=
    (Fintype.equivFin (layer D.Sel e)).toEmbedding.trans
      ⟨fun t => ⟨t.val,t.isLt.trans_le hl⟩,fun x y h => Fin.ext (congrArg (fun t : Fin (2^e) => t.val) h)⟩
  let a := (extracted D hs).comp (D.hcls χ)
  let g : I → layer D.Sel e := fun i => ⟨a (F i),by
    change (2:ℕ)^e • a (F i)=0
    rw [←map_nsmul,he,map_zero]⟩
  refine ⟨fun i => f (g i),fun i j hij => ?_⟩
  have h₀ : a (F i) = a (F j) := congrArg Subtype.val (f.injective hij)
  have hz : a (F i-F j)=0 := by rw [map_sub,h₀,sub_self]
  have ht := trace_paid D h hs (D.hcls χ (F i-F j)) hz
  rw [←map_nsmul] at ht
  obtain ⟨Q,hq,hQ⟩ := (D.hcls_zero χ _).mp ht
  have hq' : (2:ℕ)^e • D.hdiff χ Q=0 := by
    rw [hQ]
    exact congrArg Subtype.val (show (2:ℕ)^e • ((4:ℕ) • (F i-F j))=0 from by
      rw [smul_comm,smul_sub,he,he,sub_zero,smul_zero])
  refine ⟨(2:ℕ) • Q,paid_primitive D hfix Q hq hq',?_⟩
  change D.hdiff χ ((2:ℕ) • Q) = _
  rw [map_nsmul,hQ,show (8:ℕ)=2*4 by decide,mul_smul]
  rfl

end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.trace_paid
#print axioms DotsLift.CrossPrime.Triad.fixed_bound
#print axioms DotsLift.CrossPrime.Triad.paid_primitive
#print axioms DotsLift.CrossPrime.Triad.class_marks
