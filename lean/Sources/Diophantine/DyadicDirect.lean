import DotsDyadicBalance

/-! A direct positive-rational input with no bounds, congruences,
non-torsion assumptions, or explicit marked pair. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace DotsDyadic
open Reciprocal Finset
local notation "d₂" => padicNorm 2

lemma odd_total (f : Fin 5 → ℚ) (p : ℚ) (hp : p ≠ 0)
    (hf : ∀ i, d₂ (f i)=d₂ p) : d₂ (∑ i, f i)=d₂ p := by
  have hu (i : Fin 5) : d₂ (f i/p)=1 := by rw [padicNorm.div,hf,div_self (padicNorm.ne_zero hp)]
  have hsum := padicNorm.sum_lt' (s:=univ) (F:=fun i => 1-f i/p)
    (fun i _ => unit_gap (hu i)) (by norm_num)
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←sum_div] at hsum
  norm_num at hsum
  have h5 : d₂ 5=1 := by exact_mod_cast (padicNorm.nat_eq_one_iff (p:=2) 5).mpr (by decide)
  have hspecial : d₂ ((∑ i, f i)/p)=d₂ 5 := by
    apply same
    rw [h5,←padicNorm.neg (p:=2) (_-5),neg_sub]
    exact hsum
  rw [h5,padicNorm.div] at hspecial
  exact (div_eq_one_iff_eq (padicNorm.ne_zero hp)).mp hspecial

lemma other_norm {N : ℕ} (f : Fin 5 → ℚ) (h : ∀ i, 0<f i)
    (hs : ∑ i, f i = 4) (ht : ∑ i, 1/f i = (N:ℚ)+5) (j : Fin 5) :
    ∃ k, d₂ (f j) ≠ d₂ (f k) := by
  by_contra! hn
  have h₀ := odd_total f (f j) (h j).ne' (fun i => (hn i).symm)
  have h₁ := odd_total (fun i => 1/f i) (1/f j) (one_div_ne_zero (h j).ne')
    (fun i => by rw [padicNorm.div,padicNorm.div,hn i])
  rw [hs,dfour] at h₀
  rw [ht,padicNorm.div,padicNorm.one,←h₀] at h₁
  have h₂ : d₂ ((N:ℚ)+5) ≤ 1 := by exact_mod_cast padicNorm.of_nat (p:=2) (N+5)
  linarith

theorem of_collision {N : ℕ} (f : Fin 5 → ℚ) (h : ∀ i, 0<f i)
    (hs : ∑ i, f i = 4) (ht : ∑ i, 1/f i = (N:ℚ)+5)
    {i j : Fin 5} (hne : f i ≠ f j) (he : d₂ (f i) = d₂ (f j)) : Solves 5 N := by
  obtain ⟨k,hk⟩ := other_norm f h hs ht j
  have hj : j ∈ (univ : Finset (Fin 5)).erase i :=
    mem_erase.mpr ⟨(ne_of_apply_ne f hne).symm,mem_univ _⟩
  have hk' : k ∈ (univ.erase i).erase j := by
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem_univ _⟩⟩
    · intro e; exact hk (by rw [e])
    · intro e; exact hk (by rw [e,he])
  let r := ((univ.erase i).erase j).erase k
  have hr : r.card=2 := by
    unfold r
    rw [card_erase_of_mem hk',card_erase_of_mem hj,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin]
  obtain ⟨l,m,hlm,hh⟩ := card_eq_two.mp hr
  have add (g : Fin 5 → ℚ) : ∑ t, g t = g i+g j+g k+g l+g m := by
    rw [←univ.add_sum_erase g (mem_univ i),←add_sum_erase _ g hj,←add_sum_erase _ g hk']
    unfold r at hh
    rw [hh,sum_pair hlm]
    ring
  exact solves_of_mark (a:=f i) (b:=f j) (c:=f k) (d:=f l) (e:=f m)
    ⟨⟨h i,h j,h k,he,hk,hne⟩,h l,h m,(add f).symm.trans hs,
       (add (fun t => 1/f t)).symm.trans ht⟩

theorem of_distinct {N : ℕ} (f : Fin 5 → ℚ) (h : ∀ i, 0<f i)
    (hs : ∑ i, f i = 4) (ht : ∑ i, 1/f i = (N:ℚ)+5)
    (hd : Function.Injective f) : Solves 5 N := by
  have hc : ∑ i, (1-f i) = 1 := by
    rw [sum_sub_distrib,hs,sum_const,card_univ,Fintype.card_fin]
    norm_num
  obtain ⟨i,j,hne,he,-⟩ := collide f (fun i => (h i).ne') hc
    (by rw [hs];exact_mod_cast padicNorm.of_nat (p:=2) 4)
    (by rw [ht];exact_mod_cast padicNorm.of_nat (p:=2) (N+5))
  exact of_collision f h hs ht (hd.ne hne) he

theorem of_product {N : ℕ} (f : Fin 5 → ℚ) (h : ∀ i, 0<f i)
    (hd : Function.Injective f)
    (hs : (∑ i, f i)*(∑ i, 1/f i) = 4*((N:ℚ)+5)) : Solves 5 N := by
  let S := ∑ i, f i
  have hS : 0 < S := sum_pos (fun i _ => h i) univ_nonempty
  let g := fun i => (4/S)*f i
  have hu : 0<4/S := by positivity
  apply of_distinct g (fun i => mul_pos hu (h i))
  · unfold g
    rw [←mul_sum]
    exact div_mul_cancel₀ _ hS.ne'
  · have e (i : Fin 5) : 1/g i = (S/4)*(1/f i) := by unfold g;field_simp
    simp_rw [e]
    rw [←mul_sum]
    change S*_ = _ at hs
    linarith
  · exact fun i j e => hd (mul_left_cancel₀ hu.ne' e)

end DotsDyadic
#check DotsDyadic.of_product
#print axioms DotsDyadic.of_collision
#print axioms DotsDyadic.of_distinct
#print axioms DotsDyadic.of_product
