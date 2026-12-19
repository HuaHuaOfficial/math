import ReciprocalSums.Diophantine.OldProjection

/-! Work with one geometric family over every squarefree
product, without changing its points or division classes on
different edges. No topology on point cochains except local
constancy is needed. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Derivative
open ReciprocalSums.Frobenius ReciprocalSums.TateModule ReciprocalSums.Selmer Center WeierstrassCurve TateImage Inert Good
open Evaluation Matrix _root_.ReciprocalSums.EllipticCurves.Derivative.Distribution
open scoped Classical

variable {χ : Quad ℚ} {m : ℚ} {U : Axes (Geom m)} {τ : Γ ℚ}
    {p a : ℕ} {N J : Type*} [CommGroup J] {D : Distribution χ J}
    {v : N → Place χ} {P : Finset N → Geom m}

theorem AbelianAt.permute {X : Geom m} (h : AbelianAt χ X)
    {l t : List (Place χ)} (e : l.Perm t) : Derivative.product l X = Derivative.product t X := by
  induction e with
  | nil => rfl
  | cons j _ ih => rw [Derivative.product,Derivative.product,ih]
  | swap i j l => exact (h.product l).interchange _ _ _ _
  | trans _ _ hx hy => exact hx.trans hy

def indices (v : N → Place χ) (s : Finset N) : List (Place χ) :=
  s.toList.map v

theorem derived_insert {X : Geom m} (h : AbelianAt χ X) {s : Finset N}
    {i : N} (hi : i∉s) :
    product (indices v (insert i s)) X =
      diffPoint (v i).inertia ((v i).q+1) (product (indices v s) X) := by
  exact h.permute ((Finset.toList_insert hi).map v)

def derived (v : N → Place χ) (P : Finset N → Geom m) (s : Finset N) :=
  product (indices v s) (P s)

def Adjacent (j : Place χ) (X Y : Geom m) : Prop :=
  move m j.inertia X=X ∧
    ∃ (_ : Fact j.q.Prime) (k : Type) (_h : Field k) (_ : CharP k j.q) (_ : IsAlgClosed k)
      (ρ : ZI →+* k) (f : Geom m →+ fiber m j.q k),
      Reduction m j.q ρ j.frob f ∧ Inertia ρ j.inertia.val ∧ Coupled j.q f j.inertia X Y

structure Cube (U : Axes (Geom m)) (τ : Γ ℚ) (p a : ℕ) (D : Distribution χ J)
    (v : N → Place χ) (P : Finset N → Geom m) : Prop where
  abel : ∀ s, AbelianAt χ (P s)
  anti : ∀ s (g : Γ ℚ), χ g= -1 → move m (squareAt χ g) (P s)=P s
  gen : ∀ s, D.π.ker ≤ Subgroup.closure {g | move m g (P s)=P s ∨ ∃ i∈s, (v i).inertia=g}
  aux : ∀ i, ∃ b, Counted U χ τ p a b (v i).q (v i).frob
  quiet : ∀ i, Quiet D (v i).q
  edges : ∀ (s : Finset N) i, i ∉ s → Adjacent (v i) (P s) (P (insert i s))

namespace Cube
variable (c : Cube U τ p a D v P)
include c

theorem admits (s : Finset N) : D.π.ker ≤ correctable χ (derived v P s) a := by
  apply (c.gen s).trans
  rw [Subgroup.closure_le]
  rintro g (hg|⟨i,hi,rfl⟩)
  · exact ⟨0,corrects_of_fixed (((c.abel s).product_move (indices v s) g).trans
      (by rw [hg])) a⟩
  have he : s=insert i (s.erase i) := (Finset.insert_erase hi).symm
  have ha := c.edges (s.erase i) i (Finset.notMem_erase _ _)
  rw [←he] at ha
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hy⟩ := ha
  obtain ⟨b,hq⟩ := c.aux i
  obtain ⟨A,hA⟩ := counted_correction hq hy.old hy.new hy.period hy.norm
  have hj : v i ∈ indices v s := List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hi,rfl⟩
  obtain ⟨t,ht,-⟩ := move_to_front (c.abel s) hj
  unfold derived
  rw [ht]
  exact ⟨_,Corrects.product ((c.abel s).derivative _ _) hA t⟩

theorem simultaneous {K : ℕ} {ε : ℚ} (sample : Sample K ε m) (base : Base m U χ τ) :
    ∃ (Q : Finset N → Geom m) (C : Finset N → D.π.ker → Geom m), ∀ s,
      Descent (derived v P s) (Q s) a D.π.ker (C s) := by
  choose Q hQ using fun s => divide_point sample (derived v P s) a
  choose C hC using fun s => descend base (hQ s) (L:=D.π.ker) (fun g => c.admits s g.property)
  exact ⟨Q,C,hC⟩

end Cube
end ReciprocalSums.EllipticCurves.Derivative
/-! Each edge of one simultaneous system has field-level
transverse vanishing on both sides, including the old singular
reading, plus the same matrix identity for every translate. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Derivative
open ReciprocalSums.Frobenius ReciprocalSums.TateModule ReciprocalSums.Selmer Center WeierstrassCurve TateImage Inert Good
open Evaluation Matrix _root_.ReciprocalSums.EllipticCurves.Derivative.Distribution
open scoped Classical

variable {χ : Quad ℚ} {m : ℚ} {U : Axes (Geom m)} {τ : Γ ℚ}
    {p a : ℕ} {N J : Type*} [CommGroup J] {D : Distribution χ J}
    {v : N → Place χ} {P : Finset N → Geom m}

theorem zero_old {k : Type} [Field k] {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ]
    {ρ : ZI →+* k} {γ : Γ ℚ} {f : Geom m →+ fiber m ℓ k}
    {X Q : Geom m} {z : D.π.ker → Geom m} {σ : D.π.ker}
    (red : Reduction m ℓ ρ γ f) (hσ : Inertia ρ σ.val.val)
    (hx : AbelianAt χ X) (hs : move m σ.val X=X)
    (hc : Descent X Q a D.π.ker z) (j : J) :
    ipoint U a (D.points U a z σ.val j)=0 := by
  unfold points
  rw [integral_spec U (terms_tors hc σ.val j),terms_kernel]
  have h := hc.translate (D.lift j)
  apply red.special.inj_tors a
  · exact h.torsion σ
  rw [h.upstairs (by rw [hx.commute,hs]),map_sub,sub_eq_zero]
  exact red.inertia _ hσ _

structure Across (D : Distribution χ J) (U : Axes (Geom m)) (a : ℕ)
    (v : Place χ) (C B : D.π.ker → Geom m) : Prop where
  matched : D.Matches U a C B (squareAt χ v.frob) v.inertia
  old : ∀ j, ipoint U a (D.points U a C v.inertia j)=0

namespace Cube
variable (c : Cube U τ p a D v P)
include c

theorem across {K : ℕ} {ε : ℚ} (sample : Sample K ε m) (base : RealBase m U χ τ)
    (ha : 2≤a) (anti : ∀ x, D.π x * D.π (reflect χ τ x)=1)
    {s : Finset N} {i : N} (hi : i∉s) {Q Z : Geom m} {C B : D.π.ker → Geom m}
    (hC : Descent (derived v P s) Q a D.π.ker C)
    (hB : Descent (derived v P (insert i s)) Z a D.π.ker B) :
    Across D U a (v i) C B := by
  obtain ⟨ho,hf,k,hk,hch,hac,ρ,f,red,hσ,h⟩ := c.edges s i hi
  obtain ⟨b,aux⟩ := c.aux i
  have hg : squareAt χ (v i).frob ∈ D.π.ker := base.scalar_square anti _ aux.sign
  have hs : (v i).inertia ∈ D.π.ker := c.quiet i _ (to_atInertia hσ)
  have hold : move m (v i).inertia (derived v P s)=derived v P s := by
    unfold derived
    rw [(c.abel s).product_move,ho]
  have hfix (r : Finset N) :
      move m (squareAt χ (v i).frob) (product (indices v s) (P r))=
        product (indices v s) (P r) := by
    rw [(c.abel r).product_move,c.anti r _ aux.sign]
  unfold derived at hB
  rw [derived_insert (c.abel _) hi] at hB
  refine ⟨matched (g:=⟨_,hg⟩) (σ:=⟨_,hs⟩) sample base aux ha red rfl hσ
    (h.product (indices v s)) (hfix _) (hfix _) hC hB,?_⟩
  exact zero_old (σ:=⟨_,hs⟩) red hσ ((c.abel s).product _) hold hC

end Cube
end ReciprocalSums.EllipticCurves.Derivative
