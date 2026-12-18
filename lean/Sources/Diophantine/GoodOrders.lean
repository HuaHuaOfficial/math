import DotsGoodHecke

/-! Red74. Integral echelon words.  A homomorphism into a finite
rank period lattice detects zero frequency vectors.  There are thus
only finitely many possible leading indices and an *integral* word
for each of them. Denominators are cleared before using a residue map. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

namespace DotsMod.Projector
open Finset
open scoped Classical

section
variable {G : Type} [AddCommGroup G] (b : G →+ (ℕ → ℚ))

def Starts (g : G) (i : ℕ) := b g i ≠ 0 ∧ ∀ n, n < i → b g n=0
def Orders : Set ℕ := { i | ∃ g, Starts b g i }

def pivot (i : Orders b) : G := i.property.choose
lemma starts_pivot (i : Orders b) : Starts b (pivot b i) i.val := i.property.choose_spec

theorem first_index {x : G} (hx : b x ≠ 0) :
    ∃ i : Orders b, Starts b x i.val := by
  have he : ∃ i, b x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  have hn : Starts b x (Nat.find he) :=
    ⟨Nat.find_spec he,fun i hi => not_not.mp (Nat.find_min he hi)⟩
  exact ⟨⟨_,x,hn⟩,hn⟩

theorem starts_sum (s : Finset (Orders b)) (g : Orders b → ℤ) (i : Orders b)
    (hi : i∈s) (hn : g i ≠ 0)
    (hmin : ∀ j ∈ s, g j ≠ 0 → i.val ≤ j.val) :
    let w := ∑ j∈s, g j • pivot b j
    Starts b w i.val ∧ b w i.val = (g i:ℚ) * b (pivot b i) i.val := by
  have hs (n : ℕ) :
      b (∑ j∈s, g j • pivot b j) n = ∑ j∈s, (g j:ℚ)* b (pivot b j) n := by
    simp only [map_sum,map_zsmul,Finset.sum_apply,Pi.smul_apply]
    simp only [zsmul_eq_mul]
  have he : b (∑ j∈s, g j • pivot b j) i.val =
      (g i:ℚ) * b (pivot b i) i.val := by
    rw [hs,sum_eq_single_of_mem i hi]
    intro j hj hji
    by_cases hz : g j=0
    · rw [hz,Int.cast_zero,zero_mul]
    rw [(starts_pivot b j).2 _ (lt_of_le_of_ne (hmin j hj hz)
      (fun e => hji (Subtype.ext e.symm))),mul_zero]
  refine ⟨⟨?_,?_⟩,he⟩
  · rw [he]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hn) (starts_pivot b i).1
  intro n hn'
  rw [hs]
  refine sum_eq_zero (fun j hj => ?_)
  by_cases hz : g j=0
  · rw [hz,Int.cast_zero,zero_mul]
  rw [(starts_pivot b j).2 _ (lt_of_lt_of_le hn' (hmin j hj hz)),mul_zero]

theorem orders_finite {D : Type} [AddCommGroup D] [Module.Finite ℤ D]
    (r : G →+ D) (h : ∀ x, r x=0 → b x=0) : (Orders b).Finite := by
  have hi : LinearIndependent ℤ (fun i => r (pivot b i)) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    by_contra hn
    obtain ⟨j,hj,hj'⟩ := exists_min_image (s.filter (fun j => g j≠0)) Subtype.val
      ⟨i,mem_filter.mpr ⟨hi,hn⟩⟩
    obtain ⟨hj,hz⟩ := mem_filter.mp hj
    have he := (starts_sum b s g j hj hz (fun t ht he => hj' t
      (mem_filter.mpr ⟨ht,he⟩))).1.1
    have he' := h (∑ j∈s, g j • pivot b j) (by simpa only [map_sum,map_zsmul] using hg)
    exact he (congrFun he' j.val)
  exact Set.finite_coe_iff.mp hi.finite

variable [Fintype (Orders b)]

def represent (g : G) : Prop :=
  ∃ (a : ℤ) (v : Orders b → ℤ), a≠0 ∧
    a • b g = ∑ i, v i • b (pivot b i)

private lemma clear_one (x : G) (i : Orders b) (h : Starts b x i.val) :
    ∃ a c : ℤ, a ≠ 0 ∧ ∀ n ≤ i.val, b (a • x - c • pivot b i) n = 0 := by
  let q := b (pivot b i) i.val / b x i.val
  have hn := (starts_pivot b i).1
  have he : q ≠ 0 := div_ne_zero hn h.1
  refine ⟨q.num,q.den,Rat.num_ne_zero.mpr he,?_⟩
  intro n nh
  simp only [map_sub,map_zsmul,Pi.sub_apply,Pi.smul_apply]
  simp only [zsmul_eq_mul,Int.cast_natCast]
  rcases nh.eq_or_lt with rfl | H
  · have hd : (q.den:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
    have hs := (div_eq_iff hd).mp q.num_div_den
    rw [hs]
    calc
      q * (q.den:ℚ) * b x i.val - (q.den:ℚ) * b (pivot b i) i.val
          = (q.den:ℚ) * (q*b x i.val-b (pivot b i) i.val) := by ring
      _ = 0 := by rw [show q*b x i.val = _ from div_mul_cancel₀ _ h.1,sub_self,mul_zero]
  rw [h.2 n H,(starts_pivot b i).2 n H,mul_zero,mul_zero,sub_self]

private lemma put_back (x : G) (i : Orders b) {a c : ℤ} (ha : a≠0)
    (hr : represent b (a • x - c • pivot b i)) : represent b x := by
  obtain ⟨d,v,hd,h⟩ := hr
  rw [map_sub,map_zsmul,map_zsmul,smul_sub,←mul_smul,←mul_smul] at h
  refine ⟨d*a,fun j => v j + if i=j then d*c else 0,mul_ne_zero hd ha,?_⟩
  rw [sub_eq_iff_eq_add.mp h]
  simp only [add_smul,sum_add_distrib,ite_smul,zero_smul,sum_ite_eq,mem_univ,ite_true]

theorem integral_rows (x : G) : represent b x := by
  let M := univ.sup (fun i : Orders b => i.val)
  suffices h : ∀ n : ℕ, ∀ x : G, (∀ i : Orders b, n+i.val ≤ M → b x i.val = 0) →
      represent b x from h (M+1) x (by intros;omega)
  intro n
  induction n with
  | zero =>
    intro g hg
    have hz : b g = 0 := by
      by_contra hn
      obtain ⟨i,hi⟩ := first_index b hn
      apply hi.1
      apply hg
      rw [zero_add]
      exact Finset.le_sup (f:=fun i : Orders b => i.val) (mem_univ i)
    exact ⟨1,0,one_ne_zero,by simp [hz]⟩
  | succ n ih =>
    intro g hg
    by_cases hz : b g = 0
    · exact ⟨1,0,one_ne_zero,by simp [hz]⟩
    obtain ⟨i,hi⟩ := first_index b hz
    have hn : ¬(n+1+i.val≤M) := fun he => hi.1 (hg i he)
    obtain ⟨a,c,ha,h⟩ := clear_one b g i hi
    exact put_back b g i ha (ih _ (fun j hj => h _ (by omega)))
end

end DotsMod.Projector
#print axioms DotsMod.Projector.starts_sum
#print axioms DotsMod.Projector.orders_finite
#print axioms DotsMod.Projector.integral_rows