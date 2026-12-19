import ReciprocalSums.Diophantine.DerivativeCoordinates

/-! The same signed comparison holds for arbitrary finite
sums with arbitrary integral weights, not just each summand. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Inert
open scoped Classical

variable {G : Type*} [AddCommGroup G] {F : G →+ G} {a : ℕ}
    {r s : ℤ} {X Y U V : G}

def related (F : G →+ G) (a : ℕ) (r s : ℤ) : AddSubgroup (G × G) where
  carrier := {p | ∃ Q D, (2^a:ℕ) • Q=D ∧ F (F D)=D ∧ p.1=delta F Q ∧ p.2=scaled F r s D}
  zero_mem' := ⟨0,0,smul_zero _,by simp,by simp [delta],by simp [scaled]⟩
  neg_mem' := by
    rintro x ⟨Q,D,hq,hd,hg,hf⟩
    exact ⟨-Q,-D,by rw [smul_neg,hq],by rw [map_neg,map_neg,hd],
      by simp only [Prod.fst_neg,hg,delta,map_neg];abel,
      by simp only [Prod.snd_neg,hf,scaled,map_neg,smul_neg];abel⟩
  add_mem' := by
    rintro x y ⟨Q,D,hq,hd,hg,hf⟩ ⟨R,E,hr,he,hh,hk⟩
    refine ⟨Q+R,D+E,by rw [smul_add,hq,hr],by rw [map_add,map_add,hd,he],?_,?_⟩
    · simp only [Prod.fst_add,hg,hh,delta,map_add];abel
    · simp only [Prod.snd_add,hf,hk,scaled,map_add,smul_add];abel

theorem Analyzer.detect (h : Analyzer F a r s)
    (he : (X,Y)∈related F a r s) :
    (X=0 → (2:ℕ) • Y=0) ∧ (Y=0 → (8:ℕ) • X=0) := by
  obtain ⟨Q,D,hq,hD,hx,hy⟩ := he
  change X=_ at hx
  change Y=_ at hy
  rw [hx,hy]
  exact ⟨h.forward hD hq,h.backward hD hq⟩

theorem related_sum {I : Type*} (t : Finset I) (w : I → ℤ) (x y : I → G)
    (h : ∀ i∈t, (x i,y i)∈related F a r s) :
    ((∑ i ∈ t,w i • x i),∑ i ∈ t,w i • y i) ∈ related F a r s := by
  rw [show ((∑ i ∈ t,w i • x i),∑ i ∈ t,w i • y i)=
      ∑ i ∈ t,w i • (x i,y i) by
        classical
        clear h
        induction t using Finset.induction_on with
        | empty => simp
        | @insert i t hi ih => simp only [Finset.sum_insert hi,←ih];rfl]
  exact (related F a r s).sum_mem fun i hi => (related F a r s).zsmul_mem (h i hi) _

end ReciprocalSums.EllipticCurves.Inert

namespace ReciprocalSums.EllipticCurves.Derivative
open ReciprocalSums.Frobenius ReciprocalSums.TateModule ReciprocalSums.Selmer Center WeierstrassCurve TateImage Inert Good
open scoped Classical

variable {k : Type} [Field k] {ρ : ZI →+* k}
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ] {γ : Γ ℚ}
    {m : ℚ} {χ : Quad ℚ} {a : ℕ}
    {X Y Q Z : Geom m} {L : Subgroup (cutGroup χ)}
    {f : Geom m →+ fiber m ℓ k} {c b : L → Geom m}
    {σ g : L}

theorem compare (red : Reduction m ℓ ρ γ f)
    (hg : g.val.val=γ^2) (hσ : Inertia ρ σ.val.val)
    (hc : Descent X Q a L c)
    (hb : Descent (diffPoint σ.val (ℓ+1) Y) Z a L b)
    (hX : AbelianAt χ X) (hY : AbelianAt χ Y) (hfixed : move m g.val X=X)
    (hperiod : move m (σ.val^(ℓ+1)) Y=Y)
    (htrace : orbitTrace σ.val (ℓ+1) Y=pointTrace m ℓ • X)
    (hred : f Y=frob k (muBar m ℓ) (f X))
    {r s : ℤ} (hr : (ℓ:ℤ)+1=2^a*r) (hs : pointTrace m ℓ=2^a*s) :
    (f (c g),f (b σ)) ∈ related (frob k (muBar m ℓ)) a r s := by
  have hδ := (square_reduce red hg X).symm.trans (congrArg f hfixed)
  have ht : (2^a:ℕ) • f Q=f X := by rw [←map_nsmul,hc.division]
  have h1 : (f (c g),f (b σ))=((4:ℕ) • Inert.delta (frob k (muBar m ℓ)) (f Q),
      (4:ℕ) • scaled (frob k (muBar m ℓ)) r s (f X)) := by
    rw [finite_formula red hg hc hfixed,singular_formula red hσ hb hX hY hperiod htrace hred hr hs]
  rw [h1]
  exact (related _ _ _ _).nsmul_mem (show
    (Inert.delta (frob k (muBar m ℓ)) (f Q),scaled (frob k (muBar m ℓ)) r s (f X)) ∈
      related (frob k (muBar m ℓ)) a r s from ⟨f Q,f X,ht,hδ,rfl,rfl⟩) 4

end ReciprocalSums.EllipticCurves.Derivative
