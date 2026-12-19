import ReciprocalSums.Diophantine.Translate

/-! It suffices to have the trace and congruence on the
original matched CM points for all their translates. They propagate
through every other finite product of derivative operators. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Derivative
open ReciprocalSums.Selmer Center ReciprocalSums.Frobenius TateImage Inert Good Finset
open scoped Classical
variable {k : Type} [Field k] {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ]
    {m : ℚ} {χ : Quad ℚ} {f : Geom m →+ fiber m ℓ k} {σ : cutGroup χ}
    {X X' Y Y' : Geom m}

structure Coupled (ℓ : ℕ) [Fact ℓ.Prime] {k : Type} [Field k] [CharP k ℓ]
    (f : Geom m →+ fiber m ℓ k) (σ : cutGroup χ) (X Y : Geom m) : Prop where
  old : AbelianAt χ X
  new : AbelianAt χ Y
  period : move m (σ^(ℓ+1)) Y=Y
  norm : orbitTrace σ (ℓ+1) Y=pointTrace m ℓ • X
  reduction : ∀ t : cutGroup χ, f (move m t Y)=frob k (muBar m ℓ) (f (move m t X))

theorem Coupled.move_both (h : Coupled ℓ f σ X Y) (t : cutGroup χ) :
    Coupled ℓ f σ (move m t X) (move m t Y) := by
  refine ⟨h.old.transport t,h.new.transport t,by rw [h.new.commute,h.period],?_,?_⟩
  · rw [←map_zsmul,←h.norm,orbitTrace,orbitTrace,map_sum]
    exact sum_congr rfl fun j _ => h.new.commute _ _
  · intro a
    rw [←move_mul,←move_mul,h.reduction]

theorem Coupled.add (h : Coupled ℓ f σ X Y) (g : Coupled ℓ f σ X' Y') :
    Coupled ℓ f σ (X+X') (Y+Y') := by
  refine ⟨h.old.add g.old,h.new.add g.new,by rw [map_add,h.period,g.period],?_,?_⟩
  · rw [smul_add,←h.norm,←g.norm]
    simp only [orbitTrace,map_add,sum_add_distrib]
  · intro t
    rw [map_add,map_add,map_add,map_add,map_add,h.reduction,g.reduction]

theorem Coupled.zero (ℓ : ℕ) [Fact ℓ.Prime] {k : Type} [Field k] [CharP k ℓ]
    (f : Geom m →+ fiber m ℓ k) (σ : cutGroup χ) :
    Coupled ℓ f σ 0 0 :=
  ⟨abelian_zero χ,abelian_zero χ,map_zero _,by simp [orbitTrace],by simp⟩

theorem Coupled.nsmul (h : Coupled ℓ f σ X Y) (n : ℕ) :
    Coupled ℓ f σ (n • X) (n • Y) := by
  induction n with
  | zero => rw [zero_smul,zero_smul];exact Coupled.zero ℓ f σ
  | succ n ih => rw [succ_nsmul,succ_nsmul];exact ih.add h

theorem Coupled.sum {I : Type*} (t : Finset I) (x y : I → Geom m)
    (h : ∀ i ∈ t, Coupled ℓ f σ (x i) (y i)) :
    Coupled ℓ f σ (∑ i ∈ t,x i) (∑ i ∈ t,y i) := by
  induction t using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];exact Coupled.zero ℓ f σ
  | @insert i t hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Coupled.product (h : Coupled ℓ f σ X Y) (l : List (Place χ)) :
    Coupled ℓ f σ (Derivative.product l X) (Derivative.product l Y) := by
  induction l with
  | nil => exact h
  | cons p l ih =>
    rw [Derivative.product,Derivative.product,diffPoint,diffPoint]
    exact Coupled.sum _ _ _ fun j _ => (ih.move_both _).nsmul j

end ReciprocalSums.EllipticCurves.Derivative

/-! One and the same pair of integral matrices for every
conjugate of the true finite and singular evaluations. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Derivative
open ReciprocalSums.Frobenius ReciprocalSums.TateModule ReciprocalSums.Selmer Center WeierstrassCurve TateImage Inert Good
open scoped Classical

variable {k : Type} [Field k] {ρ : ZI →+* k}
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ] {γ : Γ ℚ}
    {m : ℚ} {χ : Quad ℚ} {a : ℕ}
    {X Y Q Z : Geom m} {L : Subgroup (cutGroup χ)}
    {f : Geom m →+ fiber m ℓ k} {c b : L → Geom m}
    {σ g : L}


open Evaluation Matrix

theorem coord_exists (U : Axes (Geom m)) (h : (2^a:ℕ) • X=0) :
    ∃ v : V ℤ, ipoint U a v=X := by
  rw [←Nat.cast_smul_eq_nsmul ℤ,Nat.cast_pow,Nat.cast_ofNat] at h
  obtain ⟨i,j,he⟩ := coordinates U a h
  exact ⟨![i,j],he⟩

variable {K p b₀ : ℕ} {ε : ℚ} {U : Axes (Geom m)} {τ : Γ ℚ}

theorem inert_coordinates [L.Normal] [IsAlgClosed k]
    (s : Sample K ε m) (d : RealBase m U χ τ) (aux : Counted U χ τ p a b₀ ℓ γ)
    (ha : 2≤a) (red : Reduction m ℓ ρ γ f)
    (hg : g.val.val=γ^2) (hσ : Inertia ρ σ.val.val)
    (h : Coupled ℓ f σ.val X Y) (hX : move m g.val X=X) (hY : move m g.val Y=Y)
    (hc : Descent X Q a L c)
    (hb : Descent (diffPoint σ.val (ℓ+1) Y) Z a L b) :
    ∃ A B : M ℤ, ∀ t : cutGroup χ,
      translate t b g=0 ∧
      ∀ v w : V ℤ, ipoint U a v=translate t c g → ipoint U a w=translate t b σ →
        Reads U a A B v w := by
  have hd : (2^a:ℕ) ∣ ℓ+1 :=
    dvd_trans (pow_dvd_pow 2 (Nat.le_succ a)) aux.minus
  obtain ⟨r,hr⟩ := (show (2:ℤ)^a ∣ (ℓ:ℤ)+1 by exact_mod_cast hd)
  obtain ⟨z,hs⟩ := aux.traceDvd
  have hA := red.analysis s aux d.real ha hr hs
  obtain ⟨A,B,he⟩ := hA.matrices red.special U
  refine ⟨A,B,?_⟩
  intro t
  have hm := h.move_both t
  have hb' := hb.translate t
  rw [h.new.comm_diff] at hb'
  have hx : move m g.val (move m t X)=move m t X := by rw [h.old.commute,hX]
  have hy : move m g.val (move m t Y)=move m t Y := by rw [h.new.commute,hY]
  refine ⟨transverse red hg hσ aux.minus hA.identity hy
    (by rw [hm.new.comm_diff,hy]) hb',?_⟩
  intro v w hv hw
  apply he
  rw [hv,hw]
  exact Derivative.compare red hg hσ (hc.translate t) hb' hm.old hm.new hx
    hm.period hm.norm (h.reduction t) hr hs

end ReciprocalSums.EllipticCurves.Derivative
