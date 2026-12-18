import DotsGoodOrders
import DotsGoodRecord

/-! Red77. An actual integral echelon family of elliptic Hecke defects.
Every pivot is built from a fixed finite list of old primes.  The
rational coefficient at index n is the original lift multiplied by
the chosen nonzero differential scale, on the same period lattice. -/
set_option autoImplicit false
set_option maxHeartbeats 770000
noncomputable section

namespace DotsMod.Projector.HeckeSpan
open UpperHalfPlane Filter DotsCurve.TateImage
open scoped Classical

abbrev Row := (ℍ → ℂ) × (ℕ → ℚ)

def col (m : ℚ) (F : ℍ → ℂ) (b : ℕ → ℚ) (p : ℕ) [Fact p.Prime] : Row :=
  (defect m p F,fun n =>
    (if p∣n then b (n/p) else 0) + (p:ℚ)*b (p*n) - (pointTrace m p:ℚ)*b n)

def space (m : ℚ) (F : ℍ → ℂ) (b : ℕ → ℚ) (M D : ℕ) : AddSubgroup Row :=
  AddSubgroup.closure {x | ∃ (p:ℕ) (hp : Fact p.Prime), ¬p∣M ∧ p∣D ∧ x=@col m F b p hp}

variable {m : ℚ} {F : ℍ → ℂ} {b : ℕ → ℚ} {M D d : ℕ} {L : PeriodPair} {r : ℂ}

def freq (m : ℚ) (F : ℍ → ℂ) (b : ℕ → ℚ) (M : ℕ) :
    space m F b M 0 →+ (ℕ → ℚ) where
  toFun x := x.val.2
  map_zero' := rfl
  map_add' _ _ := rfl

lemma mono (h : d∣D) : space m F b M d ≤ space m F b M D := by
  apply AddSubgroup.closure_mono
  rintro x ⟨p,hp,hn,hd,he⟩
  exact ⟨p,hp,hn,hd.trans h,he⟩

lemma old {x : Row} (h : x∈space m F b M 0) :
    ∃ d : ℕ, d≠0 ∧ x∈space m F b M d := by
  unfold space at h
  induction h using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨p,hp,hn,_,he⟩ := hx
    exact ⟨p,hp.out.ne_zero,AddSubgroup.subset_closure ⟨p,hp,hn,dvd_refl p,he⟩⟩
  | zero => exact ⟨1,one_ne_zero,AddSubgroup.zero_mem _⟩
  | neg x _ ih =>
    obtain ⟨d,hd,h⟩ := ih
    exact ⟨d,hd,AddSubgroup.neg_mem _ h⟩
  | add x y _ _ ih ik =>
    obtain ⟨d,hd,h⟩ := ih
    obtain ⟨e,he,g⟩ := ik
    exact ⟨d*e,mul_ne_zero hd he,AddSubgroup.add_mem _
      (mono (dvd_mul_right d e) h) (mono (dvd_mul_left e d) g)⟩

def Realized (L : PeriodPair) (M : ℕ) (r : ℂ) (x : Row) : Prop :=
  x.1 ∈ lifted M L ∧ x.2 0=0 ∧
    series (fun n => (x.2 n:ℂ)/r) x.1

theorem all_rows (hF : F∈lifted M L)
    (hs : series (fun n => (b n:ℂ)/r) F) (hz : b 0=0)
    {x : Row} (h : x∈space m F b M D) : Realized L M r x := by
  unfold space at h
  induction h using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨p,hp,hn,_,rfl⟩ := hx
    refine ⟨branch_lift m hn hF,by simp [col,hz],?_⟩
    have he : (fun n => ((col m F b p).2 n:ℂ)/r) =
        wave m p (fun n => (b n:ℂ)/r) := by
      funext n
      simp only [col,wave]
      split <;> push_cast <;> ring
    rw [he]
    exact hs.hecke m p
  | zero =>
    refine ⟨AddSubgroup.zero_mem _,rfl,fun z => ?_⟩
    simp
  | neg x _ ih =>
    refine ⟨AddSubgroup.neg_mem _ ih.1,by simp [ih.2.1],fun z => ?_⟩
    refine (ih.2.2 z).neg.congr_fun fun n => ?_
    simp [neg_div,neg_mul]
  | add x y _ _ ih ik =>
    refine ⟨AddSubgroup.add_mem _ ih.1 ik.1,by simp [ih.2.1,ik.2.1],fun z => ?_⟩
    refine ((ih.2.2 z).add (ik.2.2 z)).congr_fun fun n => ?_
    simp [add_div,add_mul]

theorem finite [NeZero M] (hr : r≠0) (hF : F∈lifted M L)
    (hs : series (fun n => (b n:ℂ)/r) F) (hz : b 0=0) :
    (Orders (freq m F b M)).Finite := by
  obtain ⟨S,B,hB⟩ := recorder M L
  let W : space m F b M 0 →+ lifted M L :=
    { toFun := fun x => ⟨x.val.1,(all_rows hF hs hz x.property).1⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine orders_finite _ (B.comp W) ?_
  intro x hx
  obtain ⟨c,hc⟩ := hB (W x) hx
  change x.val.1 = Function.const ℍ c at hc
  have h := all_rows hF hs hz x.property
  have he : c=0 := by
    have hh := tendsto_nhds_unique (f:=x.val.1) (by rw [hc];exact tendsto_const_nhds)
      h.2.2.limit
    simpa only [h.2.1,Rat.cast_zero,zero_div] using hh
  funext n
  have hr' := h.2.2.zero (Eventually.of_forall fun z => by rw [hc,he];rfl) n
  change x.val.2 n = 0
  exact Rat.cast_eq_zero.mp ((div_eq_zero_iff.mp hr').resolve_right hr)

variable [Fintype (Orders (freq m F b M))]

theorem common :
    ∃ D : ℕ, D ≠ 0 ∧ ∀ i : Orders (freq m F b M),
      (pivot (freq m F b M) i).val ∈ space m F b M D := by
  choose d hd hh using fun i : Orders (freq m F b M) =>
    old (pivot (freq m F b M) i).property
  refine ⟨∏ i, d i,Finset.prod_ne_zero_iff.mpr (fun i _ => hd i),?_⟩
  intro i
  exact mono (Finset.dvd_prod_of_mem d (Finset.mem_univ i)) (hh i)

omit [Fintype (Orders (freq m F b M))] in
lemma deters (hF : F∈lifted M L)
    (hs : series (fun n => (b n:ℂ)/r) F) (hz : b 0=0)
    (g h : space m F b M 0) (he : freq m F b M g=freq m F b M h) :
    g.val.1=h.val.1 := by
  have hg := (all_rows hF hs hz g.property).2.2
  change g.val.2=h.val.2 at he
  rw [he] at hg
  exact funext fun z => (hg z).unique ((all_rows hF hs hz h.property).2.2 z)

theorem represent_prime (hF : F∈lifted M L)
    (hs : series (fun n => (b n:ℂ)/r) F) (hz : b 0=0)
    {p : ℕ} [hp : Fact p.Prime] (h : ¬p∣M) :
    ∃ (a : ℤ) (v : Orders (freq m F b M) → ℤ), a≠0 ∧
      a • defect m p F =
        ∑ i,v i • (pivot (freq m F b M) i).val.1 := by
  let g : space m F b M 0 :=
    ⟨col m F b p,AddSubgroup.subset_closure ⟨p,hp,h,dvd_zero _,rfl⟩⟩
  obtain ⟨a,v,ha,he⟩ := integral_rows (freq m F b M) g
  refine ⟨a,v,ha,?_⟩
  let j : space m F b M 0 →+ (ℍ → ℂ) :=
    { toFun := fun x => x.val.1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hx : j (a • g) = j (∑ i, v i • pivot (freq m F b M) i) :=
    deters hF hs hz (a • g) (∑ i, v i • pivot (freq m F b M) i)
      (by simp only [map_sum,map_zsmul];exact he)
  rw [map_zsmul,map_sum] at hx
  simp only [map_zsmul] at hx
  exact hx

end DotsMod.Projector.HeckeSpan
#print axioms DotsMod.Projector.HeckeSpan.finite
#print axioms DotsMod.Projector.HeckeSpan.common
#print axioms DotsMod.Projector.HeckeSpan.represent_prime