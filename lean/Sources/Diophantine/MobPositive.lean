import DotsMobSwitch

/-! No injectivity, marked pair, individual upper bounds, congruences
or parity assumptions on the input. The positive product predicate
is exactly equivalent for every natural target. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace DotsDyadic.Mobile
open Reciprocal
local notation "d₂" => padicNorm 2
variable {N : ℕ} {a b c d e : ℚ}

open Finset

theorem Bad.flat (h : Bad N a a a a a) : False := by
  have hv : a=4/5 := by linarith [h.total]
  have hi := h.inv
  rw [hv] at hi
  norm_num at hi
  have hn : (4:ℚ)*N=5 := by linarith
  have ht : 4*N=5 := by exact_mod_cast hn
  omega

theorem Bad.tight (h : Bad N a a a a b) : False := by
  apply h.wheel.wheel.four_same
  intro hab
  subst b
  exact h.flat

theorem Bad.triplicate (h : Bad N a a a b c) : False := by
  have hab : a≠b := by rintro rfl; exact h.tight
  have hac : a≠c := by rintro rfl; exact h.outer.tight
  have hbc : b≠c := by rintro rfl; exact h.wheel.push.triple_pair hab
  exact h.wheel.outer.rep hab hac hbc

theorem Bad.twice (h : Bad N a a b b c) : False := by
  have hab : a≠b := by rintro rfl; exact h.triplicate
  have hac : a≠c := by rintro rfl; exact h.push.push.triplicate
  have hbc : b≠c := by rintro rfl; exact h.wheel.wheel.triplicate
  exact h.two_pairs hab hac hbc

theorem Bad.duplicate (h : Bad N a a b c d) : False := by
  have hab : a≠b := by rintro rfl; exact h.triplicate
  have hac : a≠c := by rintro rfl; exact h.push.outer.triplicate
  have had : a≠d := by rintro rfl; exact h.push.push.triplicate
  have hbc : b≠c := by rintro rfl; exact h.twice
  have hbd : b≠d := by rintro rfl; exact h.outer.twice
  have hcd : c≠d := by rintro rfl; exact h.push.twice
  exact h.four hab hac had hbc hbd hcd

theorem positive_normal (f : Fin 5 → ℚ) (h : ∀ i, 0<f i)
    (hs : ∑ i, f i = 4) (ht : ∑ i, 1/f i = (N:ℚ)+5) : Solves 5 N := by
  have hc : ∑ i, (1-f i) = 1 := by
    rw [sum_sub_distrib,hs,sum_const,card_univ,Fintype.card_fin]
    norm_num
  obtain ⟨i,j,hne,he,_⟩ := collide f (fun i => (h i).ne') hc
    (by rw [hs];exact_mod_cast padicNorm.of_nat (p:=2) 4)
    (by rw [ht];exact_mod_cast padicNorm.of_nat (p:=2) (N+5))
  by_contra hn
  have hij : f i=f j := by
    by_contra h'
    exact hn (of_collision f h hs ht h' he)
  have hj : j ∈ (univ : Finset (Fin 5)).erase i :=
    mem_erase.mpr ⟨hne.symm,mem_univ _⟩
  have hr : ((univ.erase i).erase j).card = 3 := by
    rw [card_erase_of_mem hj,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  obtain ⟨k,l,m,hkl,hkm,hlm,hh⟩ := card_eq_three.mp hr
  have add (g : Fin 5 → ℚ) : ∑ t, g t = g i+g j+g k+g l+g m := by
    rw [←univ.add_sum_erase g (mem_univ i),←add_sum_erase _ g hj,hh,
      sum_insert (by simp [hkl,hkm]),sum_pair hlm]
    ring
  have hu : Bad N (f i) (f j) (f k) (f l) (f m) :=
    ⟨hn,h i,h j,h k,h l,h m,(add f).symm.trans hs,(add (fun i => 1/f i)).symm.trans ht⟩
  rw [hij] at hu
  exact hu.duplicate

theorem positive (f : Fin 5 → ℚ) (h : ∀ i, 0<f i)
    (hs : (∑ i, f i)*(∑ i, 1/f i) = 4*((N:ℚ)+5)) : Solves 5 N := by
  let S := ∑ i, f i
  have hS : 0 < S := sum_pos (fun i _ => h i) univ_nonempty
  let g := fun i => (4/S)*f i
  have hu : 0<4/S := by positivity
  apply positive_normal g (fun i => mul_pos hu (h i))
  · unfold g
    rw [←mul_sum]
    exact div_mul_cancel₀ _ hS.ne'
  · have h' (i : Fin 5) : 1/g i = (S/4)*(1/f i) := by unfold g;field_simp
    simp_rw [h']
    rw [←mul_sum]
    change S*_ = _ at hs
    linarith

theorem positive_iff (N : ℕ) :
    Solves 5 N ↔ ∃ f : Fin 5 → ℚ, (∀ i, 0<f i) ∧
      (∑ i, f i)*(∑ i, 1/f i) = 4*((N:ℚ)+5) := by
  refine ⟨fun h => ?_, fun ⟨f,h,hs⟩ => positive f h hs⟩
  obtain ⟨x,hx,hN⟩ := h
  let a : Fin 5 → ℚ := fun i => (x i : ℚ)
  let S := ∑ i, a i
  let f : Fin 5 → ℚ := fun i => (S - a i)/S
  have ha (i : Fin 5) : 0 < a i := by unfold a; exact_mod_cast hx i
  have hS : 0 < S := Finset.sum_pos (fun i _ => ha i) univ_nonempty
  have hd (i : Fin 5) : 0 < S-a i := by
    apply sub_pos.mpr
    obtain ⟨j,hj⟩ := exists_ne i
    exact single_lt_sum hj (mem_univ i) (mem_univ j) (ha j) (fun k _ _ => (ha k).le)
  have hf (i : Fin 5) : 0 < f i ∧ f i < 1 :=
    ⟨div_pos (hd i) hS,(div_lt_one hS).mpr (sub_lt_self S (ha i))⟩
  have hs : ∑ i, f i = 4 := by
    unfold f
    rw [←sum_div,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    change (↑(5:ℕ)*S-S) / S = 4
    field_simp
    norm_num
  have hin (i : Fin 5) : 1 / f i = 1 + a i/(S-a i) := by
    have hsp := hd i
    unfold f
    field_simp
    ring
  have ht : ∑ i, 1 / f i = 5 + (N : ℚ) := by
    simp_rw [hin]
    change (∑ i, a i/(S-a i)) = (N:ℚ) at hN
    rw [sum_add_distrib,hN,sum_const,card_univ,Fintype.card_fin]
    norm_num
  exact ⟨f,fun i => (hf i).1,by rw [hs,ht,add_comm 5]⟩

end DotsDyadic.Mobile
#check DotsDyadic.Mobile.positive
#check DotsDyadic.Mobile.positive_iff
#print axioms DotsDyadic.Mobile.positive
#print axioms DotsDyadic.Mobile.positive_iff
