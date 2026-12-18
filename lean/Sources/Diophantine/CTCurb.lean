import DotsCTRaw

/-! # Boundaries with the actual advancing clock

At width n the occupied indices are j<n.  A local or global boundary is
always an E[2^e]-boundary at the *same* precision and width. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace DotsCT.Bank
open DotsCurve AstraSelmer Filter Finset
open scoped Classical

variable {K:Type} [Field K] {m:K} {e n b r:ℕ} {t:Γ K→ℕ}

def skew (m:K) (t:Γ K→ℕ) (n:ℕ) (σ:Γ K) : (ℕ→Geom m) →+ (ℕ→Geom m) where
  toFun x j:=∑l∈range n,(t σ).choose l • act m σ (x (j+l))
  map_zero':=by funext j; simp
  map_add' x y:=by funext j; simp only [Pi.add_apply,act_add,smul_add,sum_add_distrib]

theorem skew_apply (m:K) (t:Γ K→ℕ) (n:ℕ) (σ:Γ K) (x:ℕ→Geom m) (j:ℕ) :
    skew m t n σ x j=∑l∈range n,(t σ).choose l • act m σ (x (j+l)) := rfl

def edge (m:K) (t:Γ K→ℕ) (n:ℕ) : (ℕ→Geom m) →+ Row m where
  toFun x σ:=skew m t n σ x-x
  map_zero':=by funext σ; rw [map_zero,sub_zero];rfl
  map_add' x y:=by funext σ; rw [map_add,Pi.add_apply,add_sub_add_comm]

theorem edge_apply (m:K) (t:Γ K→ℕ) (n:ℕ) (x:ℕ→Geom m) (σ:Γ K) :
    edge m t n x σ=skew m t n σ x-x := rfl

def Walls (m:K) (t:Γ K→ℕ) (n e:ℕ) : AddSubgroup (Row m) where
  carrier:={y|∃x:ℕ→Geom m,(∀j,n≤j→x j=0) ∧ (∀j,(2:ℕ)^e • x j=0) ∧ edge m t n x=y}
  zero_mem':=⟨0,fun _ _=>rfl,fun _=>smul_zero _,map_zero _⟩
  add_mem':=by
    rintro x y ⟨p,hp,ap,rfl⟩ ⟨q,hq,aq,rfl⟩
    refine ⟨p+q,fun j h=>?_,fun j=>?_,map_add _ _ _⟩
    · simp only [Pi.add_apply,hp j h,hq j h,zero_add]
    · simp only [Pi.add_apply,smul_add,ap,aq,zero_add]
  neg_mem':=by
    rintro x ⟨p,hp,ap,rfl⟩
    refine ⟨-p,fun j h=>?_,fun j=>?_,map_neg _ _⟩
    · simp only [Pi.neg_apply,hp j h,neg_zero]
    · simp only [Pi.neg_apply,smul_neg,ap,neg_zero]

theorem skew_raise (t:Γ K→ℕ) {x:ℕ→Geom m} (hx:∀j,n≤j→x j=0)
    (h:n≤b) (σ:Γ K) : skew m t n σ x=skew m t b σ x := by
  funext j
  apply sum_subset (range_mono h)
  intro l _ hl
  have h':n≤j+l:=by simp only [mem_range] at hl; omega
  rw [hx _ h',act_zero,smul_zero]

theorem edge_raise (t:Γ K→ℕ) {x:ℕ→Geom m} (hx:∀j,n≤j→x j=0)
    (h:n≤b) : edge m t n x=edge m t b x := by
  funext σ
  rw [edge_apply,edge_apply,skew_raise t hx h]

theorem Walls_mono (m:K) (t:Γ K→ℕ) (h:n≤b) (e:ℕ) : Walls m t n e ≤ Walls m t b e := by
  rintro y ⟨x,hx,he,rfl⟩
  exact ⟨x,fun j hj=>hx j (h.trans hj),he,(edge_raise t hx h).symm⟩

theorem edge_short (t:Γ K→ℕ) {x:ℕ→Geom m} (hx:∀j,n≤j→x j=0) :
    edge m t n x∈lane m n := by
  intro σ j hj
  rw [edge_apply,Pi.sub_apply,skew_apply,hx _ hj,sub_zero]
  apply sum_eq_zero
  intro l _
  rw [hx _ (by omega),act_zero,smul_zero]

theorem edge_shift (t:Γ K→ℕ) {x:ℕ→Geom m} (hx:∀j,n+b≤j→x j=0) :
    move m b (edge m t (n+b) x)=edge m t n (fun j=>x (j+b)) := by
  have hn : ∀j,n≤j→x (j+b)=0:=fun j hj=>hx _ (by omega)
  rw [edge_raise t (x:=fun j=>x (j+b)) hn (show n≤n+b by omega)]
  funext σ j
  change skew m t (n+b) σ x (j+b)-x (j+b)=skew m t (n+b) σ (fun k=>x (k+b)) j-x (j+b)
  simp only [skew_apply,add_right_comm j b]

theorem Walls_shift {y:Row m} (hy:y∈Walls m t (n+b) e) :
    move m b y∈Walls m t n e := by
  obtain ⟨x,hx,he,rfl⟩:=hy
  exact ⟨fun j=>x (j+b),fun _ h=>hx _ (by omega),fun _=>he _,(edge_shift t hx).symm⟩

theorem Walls_step {y:Row m} (hy:y∈Walls m t n e) (b:ℕ) :
    move m b y∈Walls m t n e := by
  exact Walls_shift (Walls_mono m t (show n≤n+b by omega) e hy)

@[simp] theorem skew_head (t:Γ K→ℕ) {x:ℕ→Geom m} (hx:∀j,n+1≤j→x j=0) (σ:Γ K) :
    skew m t (n+1) σ x n=act m σ (x n) := by
  rw [skew_apply,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simp
  intro l _ hl
  rw [hx _ (by omega),act_zero,smul_zero]

theorem edge_head (t:Γ K→ℕ) {x:ℕ→Geom m} (hx:∀j,n+1≤j→x j=0) (σ:Γ K) :
    edge m t (n+1) x σ n=act m σ (x n)-x n := by
  rw [edge_apply,Pi.sub_apply,skew_head t hx]

#print axioms skew_apply
#print axioms edge_apply
#print axioms Walls_mono
#print axioms edge_short
#print axioms edge_shift
#print axioms Walls_shift
#print axioms Walls_step
#print axioms edge_head
end DotsCT.Bank
end
