import DotsFiniteModel

/-! CP257a. Every element of the integral sheet with residual value
one has two-power periods in each open quotient. Compactness suffices;
no logarithm or denominator is involved. -/
noncomputable section
namespace DotsCurve.Derivative.Distribution
open Evaluation Filter Matrix
open scoped Classical Topology PowerSeries.WithPiTopology

attribute [local instance] compact_sheet countable_sheet

theorem ratio {x : S} (hx : origin x=1) {i j : ℕ} (h : i<j) :
    ∃ c : S, origin c=0 ∧ x^(2^j)-1=c*(x^(2^i)-1) := by
  induction j, h using Nat.le_induction with
  | base =>
    refine ⟨x^(2^i)+1,by rw [map_add,map_pow,hx,one_pow,map_one];decide,?_⟩
    rw [pow_succ,pow_mul]
    ring
  | succ j _ ih =>
    obtain ⟨c,hc,he⟩ := ih
    refine ⟨(x^(2^j)+1)*c,by rw [map_mul,hc,mul_zero],?_⟩
    rw [pow_succ,pow_mul,mul_assoc,←he]
    ring

theorem eventual_period {x : S} (hx : origin x=1) {V : Ideal S}
    (hV : (V:Set S)∈𝓝 (0:S)) :
    ∀ᶠ n : ℕ in atTop, (Ideal.Quotient.mk V x)^(2^n)=1 := by
  obtain ⟨y,φ,hφ,ht⟩ := CompactSpace.tendsto_subseq (fun n : ℕ => x^(2^n))
  have hh := (ht.comp (tendsto_add_atTop_nat 1)).sub ht
  rw [sub_self] at hh
  obtain ⟨n,hn⟩ := (hh.eventually hV).exists
  change x^(2^φ (n+1))-x^(2^φ n)∈V at hn
  obtain ⟨c,hc,he⟩ := ratio hx (hφ (Nat.lt_succ_self n))
  have hu : IsUnit (c-1) := (origin_unit _).mpr (by rw [map_sub,hc,map_one];decide)
  obtain ⟨a,ha⟩ := hu.exists_left_inv
  have hm : x^(2^φ n)-1∈V := by
    have hm := V.mul_mem_left a hn
    have hr : x^(2^φ (n+1))-x^(2^φ n)=(c-1)*(x^(2^φ n)-1) := by linear_combination he
    rwa [hr,←mul_assoc,ha,one_mul] at hm
  have hp : (Ideal.Quotient.mk V x)^(2^φ n)=1 := by
    rw [←map_pow,←sub_eq_zero,←map_one (Ideal.Quotient.mk V),←map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hm
  filter_upwards [eventually_ge_atTop (φ n)] with j hj
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hj
  rw [hb,pow_add,pow_mul,hp,one_pow]

def cyclic {R : Type*} [CommRing R] {x : R} {a : ℕ} (hx : x^(2^a)=1) :
    Multiplicative (ZMod (2^a)) →* R where
  toFun j := x ^ j.toAdd.val
  map_one' := by simp
  map_mul' j k := by
    change x ^ (j.toAdd+k.toAdd).val = x ^ j.toAdd.val * x ^ k.toAdd.val
    rw [ZMod.val_add,←pow_add]
    let b := j.toAdd.val + k.toAdd.val
    calc
      x ^ (b % 2^a) = x ^ (b % 2^a + 2^a * (b / 2^a)) := by
        rw [pow_add,pow_mul,hx,one_pow,mul_one]
      _ = x ^ b := by rw [Nat.mod_add_div]

end DotsCurve.Derivative.Distribution
#print axioms DotsCurve.Derivative.Distribution.eventual_period
#print axioms DotsCurve.Derivative.Distribution.cyclic

/-! CP257b. Actual rectangular weights from two given dyadic quotient
coordinates. The height-character witness is just one vector in
the image. No p-adic binomial theorem or fixed normalization chosen. -/
noncomputable section
namespace DotsCurve.Derivative.Distribution
open Evaluation Center AstraSelmer G5.AstraTate Filter Horizontal PowerSeries
open scoped Classical Topology PowerSeries.WithPiTopology

attribute [local instance] compact_sheet

abbrev Cyc (a : ℕ) := Multiplicative (ZMod (2^a))

variable {I : Type*} {J : I → Type*} [∀ i, CommGroup (J i)]
    {u : Ultrafilter I} {a b : I → ℕ} {k : Type*} [Field k] {n : ℕ}

def primary : S := 1+X
def secondary : S := 1+C X

theorem primary_height (π : ArithmeticFiber n →+* k) :
    atHeight π primary=ζAt π := by
  change π (bounded _ (PowerSeries.map (specialize (two_mem two_adic_irreducible) n)
       (swapVars ℤ_[2] (1+X))))=_
  rw [map_add,map_one,swap_X,←map_one (C (R:=PowerSeries ℤ_[2])),←map_add,
      map_C,specialize_generator]
  rfl

def rectangle (α : ∀ i, J i →* Cyc (a i)) (β : ∀ i, J i →* Cyc (b i))
    (i : I) (j : J i) : S :=
  primary ^ (α i j).toAdd.val * secondary ^ (β i j).toAdd.val

theorem rectangle_compatible
    (ha : Tendsto a (u:Filter I) atTop) (hb : Tendsto b (u:Filter I) atTop)
    (α : ∀ i, J i →* Cyc (a i)) (β : ∀ i, J i →* Cyc (b i)) :
    Compatible u (rectangle α β) := by
  have hp : origin primary=1 := by simp [origin,primary]
  have hs : origin secondary=1 := by simp [origin,secondary]
  intro V hV
  filter_upwards [ha.eventually (eventual_period hp hV),
    hb.eventually (eventual_period hs hV)] with i hi hi'
  refine ⟨((cyclic hi).comp (α i))*((cyclic hi').comp (β i)),fun j => ?_⟩
  rw [rectangle,map_mul,map_pow,map_pow]
  rfl

theorem rectangle_witness {χ : Quad ℚ} (Δ : ∀ i, Distribution χ (J i))
    {α : ∀ i, J i →* Cyc (a i)} {β : ∀ i, J i →* Cyc (b i)}
    (h : Compatible u (rectangle α β))
    (π : ArithmeticFiber n →+* k) {r : ℕ}
    (he : ∀ᶠ i in (u:Filter I), ∃ j, (α i j).toAdd.val=2^r ∧ β i j=1) :
    ∃ x, TateImage.weight (diagonal Δ) (h.evaluation (atHeight π)) x=ζAt π ^ (2^r) := by
  have hh (i : I) : ∃ j, (∃ z, (α i z).toAdd.val=2^r ∧ β i z=1) →
      rectangle α β i j=primary ^ (2^r) := by
    by_cases h' : ∃ z, (α i z).toAdd.val=2^r ∧ β i z=1
    · obtain ⟨z,hz,hz'⟩ := h'
      exact ⟨z,fun _ => by simp [rectangle,hz,hz']⟩
    exact ⟨1,fun e => (h' e).elim⟩
  choose j hj using hh
  have hf : h.family j=primary ^ (2^r) :=
    tendsto_nhds_unique (toU u (fun i => rectangle α β i (j i)))
      (tendsto_const_nhds.congr' (he.mono fun i hi => (hj i hi).symm))
  refine ⟨fun i => (Δ i).lift (j i),?_⟩
  change atHeight π (h.family (fun i => (Δ i).π ((Δ i).lift (j i))))=_
  simp only [section_eq,hf,map_pow,primary_height]

end DotsCurve.Derivative.Distribution
#print axioms DotsCurve.Derivative.Distribution.rectangle_compatible
#print axioms DotsCurve.Derivative.Distribution.rectangle_witness
