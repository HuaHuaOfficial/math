import DotsCrossGArtin
import DotsCTCurb

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace DotsLift.CrossPrime.Triad.Bank
open AstraSelmer (Γ)
open Artin (act act_zero act_add)
open Filter Finset
open scoped Classical

variable {K:Type} [Field K] {α β:K} {e n b r:ℕ} {t:Γ K→ℕ}

abbrev Row (α β:K) := Γ K→ℕ→Geom α β
def move (α β:K) (b:ℕ) : Row α β →+ Row α β where
  toFun x σ j:=x σ (j+b)
  map_zero':=rfl
  map_add' _ _:=rfl

def lane (α β:K) (n:ℕ) : AddSubgroup (Row α β) where
  carrier:={x|∀σ j,n≤j→x σ j=0}
  zero_mem':=fun _ _ _=>rfl
  add_mem':=by
    intro x y hx hy σ j h
    exact (congrArg₂ (·+·) (hx σ j h) (hy σ j h)).trans (zero_add _)
  neg_mem':=by
    intro x hx σ j h
    exact (congrArg Neg.neg (hx σ j h)).trans neg_zero

def skew (α β:K) (t:Γ K→ℕ) (n:ℕ) (σ:Γ K) : (ℕ→Geom α β) →+ (ℕ→Geom α β) where
  toFun x j:=∑l∈range n,(t σ).choose l • act α β σ (x (j+l))
  map_zero':=by funext j; simp
  map_add' x y:=by
    funext j
    rw [Pi.add_apply,←sum_add_distrib]
    apply sum_congr rfl
    intro l _
    rw [Pi.add_apply,act_add]
    exact smul_add ((t σ).choose l) (act α β σ (x (j+l))) (act α β σ (y (j+l)))

theorem skew_apply (α β:K) (t:Γ K→ℕ) (n:ℕ) (σ:Γ K) (x:ℕ→Geom α β) (j:ℕ) :
    skew α β t n σ x j=∑l∈range n,(t σ).choose l • act α β σ (x (j+l)) := rfl

def edge (α β:K) (t:Γ K→ℕ) (n:ℕ) : (ℕ→Geom α β) →+ Row α β where
  toFun x σ:=skew α β t n σ x-x
  map_zero':=by funext σ; rw [map_zero,sub_zero];rfl
  map_add' x y:=by funext σ; rw [map_add,Pi.add_apply,add_sub_add_comm]

theorem edge_apply (α β:K) (t:Γ K→ℕ) (n:ℕ) (x:ℕ→Geom α β) (σ:Γ K) :
    edge α β t n x σ=skew α β t n σ x-x := rfl

def Walls (α β:K) (t:Γ K→ℕ) (n e:ℕ) : AddSubgroup (Row α β) where
  carrier:={y|∃x:ℕ→Geom α β,(∀j,n≤j→x j=0) ∧ (∀j,(2:ℕ)^e • x j=0) ∧ edge α β t n x=y}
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

theorem skew_raise (t:Γ K→ℕ) {x:ℕ→Geom α β} (hx:∀j,n≤j→x j=0)
    (h:n≤b) (σ:Γ K) : skew α β t n σ x=skew α β t b σ x := by
  funext j
  apply sum_subset (range_mono h)
  intro l _ hl
  have h':n≤j+l:=by simp only [mem_range] at hl; omega
  rw [hx _ h',act_zero]
  simp

theorem edge_raise (t:Γ K→ℕ) {x:ℕ→Geom α β} (hx:∀j,n≤j→x j=0)
    (h:n≤b) : edge α β t n x=edge α β t b x := by
  funext σ
  rw [edge_apply,edge_apply,skew_raise t hx h]

theorem Walls_mono (α β:K) (t:Γ K→ℕ) (h:n≤b) (e:ℕ) : Walls α β t n e ≤ Walls α β t b e := by
  rintro y ⟨x,hx,he,rfl⟩
  exact ⟨x,fun j hj=>hx j (h.trans hj),he,(edge_raise t hx h).symm⟩

theorem edge_short (t:Γ K→ℕ) {x:ℕ→Geom α β} (hx:∀j,n≤j→x j=0) :
    edge α β t n x∈lane α β n := by
  intro σ j hj
  rw [edge_apply,Pi.sub_apply,skew_apply,hx _ hj,sub_zero]
  apply sum_eq_zero
  intro l _
  rw [hx _ (by omega),act_zero]
  simp

theorem edge_shift (t:Γ K→ℕ) {x:ℕ→Geom α β} (hx:∀j,n+b≤j→x j=0) :
    move α β b (edge α β t (n+b) x)=edge α β t n (fun j=>x (j+b)) := by
  have hn : ∀j,n≤j→x (j+b)=0:=fun j hj=>hx _ (by omega)
  rw [edge_raise t (x:=fun j=>x (j+b)) hn (show n≤n+b by omega)]
  funext σ j
  change skew α β t (n+b) σ x (j+b)-x (j+b)=skew α β t (n+b) σ (fun k=>x (k+b)) j-x (j+b)
  simp only [skew_apply,add_right_comm j b]

theorem Walls_shift {y:Row α β} (hy:y∈Walls α β t (n+b) e) :
    move α β b y∈Walls α β t n e := by
  obtain ⟨x,hx,he,rfl⟩:=hy
  exact ⟨fun j=>x (j+b),fun _ h=>hx _ (by omega),fun _=>he _,(edge_shift t hx).symm⟩

theorem Walls_step {y:Row α β} (hy:y∈Walls α β t n e) (b:ℕ) :
    move α β b y∈Walls α β t n e := by
  exact Walls_shift (Walls_mono α β t (show n≤n+b by omega) e hy)

@[simp] theorem skew_head (t:Γ K→ℕ) {x:ℕ→Geom α β} (hx:∀j,n+1≤j→x j=0) (σ:Γ K) :
    skew α β t (n+1) σ x n=act α β σ (x n) := by
  rw [skew_apply,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simp
  intro l _ hl
  rw [hx _ (by omega),act_zero]
  simp

theorem edge_head (t:Γ K→ℕ) {x:ℕ→Geom α β} (hx:∀j,n+1≤j→x j=0) (σ:Γ K) :
    edge α β t (n+1) x σ n=act α β σ (x n)-x n := by
  rw [edge_apply,Pi.sub_apply,skew_head t hx]

#print axioms skew_apply

#print axioms Walls_mono
#print axioms Walls_step
#print axioms edge_head
end DotsLift.CrossPrime.Triad.Bank
end
