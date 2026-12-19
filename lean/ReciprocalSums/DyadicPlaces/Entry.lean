import ReciprocalSums.Threshold
import Mathlib.NumberTheory.Padics.PadicNorm

/-!
No decomposition by size or by the target value. If distinct indices
can only collide at norm 1, the two integral sums force all coordinates
to have norm 1. Their complements would sum to 1 in 2ℤ₂, impossible.
-/
set_option autoImplicit false
namespace ReciprocalSums.Diophantine.Dyadic
open Reciprocal Finset

lemma unit_gap {q : ℚ} (h : padicNorm 2 q = 1) :
    padicNorm 2 (1-q) < 1 := by
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have he : padicNorm 2 (q.num : ℚ) = padicNorm 2 (q.den : ℚ) := by
    apply (div_eq_one_iff_eq (padicNorm.ne_zero hd)).mp
    rw [← padicNorm.div, q.num_div_den,h]
  have ho : ¬2 ∣ q.den := by
    intro hv
    have hu := (padicNorm.nat_lt_one_iff (p:=2) q.den).mpr hv
    rw [← he, padicNorm.int_lt_one_iff] at hu
    have ht : 2 ∣ q.num.natAbs := Int.natAbs_dvd_natAbs.mpr hu
    have hm := Nat.dvd_gcd ht hv
    rw [q.reduced.gcd_eq_one] at hm
    omega
  have hd1 := (padicNorm.nat_eq_one_iff (p:=2) q.den).mpr ho
  have hp := (padicNorm.int_eq_one_iff (p:=2) q.num).mp (he.trans hd1)
  have hsub : (2:ℤ) ∣ (q.den:ℤ)-q.num := by omega
  have hlt := (padicNorm.int_lt_one_iff (p:=2) ((q.den:ℤ)-q.num)).mpr hsub
  have eq : 1-q = (((q.den:ℤ)-q.num : ℤ):ℚ) / (q.den:ℚ) := by
    rw [Int.cast_sub,Int.cast_natCast,sub_div,div_self hd,q.num_div_den]
  rw [eq,padicNorm.div,hd1,div_one]
  exact hlt

lemma bounded_of_only_unit {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℚ) (hs : padicNorm 2 (∑ i, f i) ≤ 1)
    (hc : ∀ i j, i ≠ j → padicNorm 2 (f i) = padicNorm 2 (f j) →
      padicNorm 2 (f i) = 1) (x : ι) : padicNorm 2 (f x) ≤ 1 := by
  classical
  obtain ⟨i,hi,hm⟩ := univ.exists_max_image (fun i => padicNorm 2 (f i)) univ_nonempty
  apply le_trans (hm x (mem_univ x))
  by_contra! h
  have he : ∀ j ∈ univ.erase i, padicNorm 2 (f j) < padicNorm 2 (f i) := by
    intro j hj
    apply lt_of_le_of_ne (hm j (mem_univ j))
    intro he
    exact h.ne' (hc i j (mem_erase.mp hj).1.symm he.symm)
  have hr := padicNorm.sum_lt' he (zero_lt_one.trans h)
  rw [←univ.add_sum_erase f hi,padicNorm.add_eq_max_of_ne hr.ne',max_eq_left hr.le] at hs
  exact h.not_ge hs

lemma collide {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℚ) (h : ∀ i, f i ≠ 0)
    (hc : ∑ i, (1 - f i) = 1)
    (hs : padicNorm 2 (∑ i, f i) ≤ 1) (ht : padicNorm 2 (∑ i, 1 / f i) ≤ 1) :
    ∃ i j, i ≠ j ∧ padicNorm 2 (f i) = padicNorm 2 (f j) ∧ padicNorm 2 (f i) ≠ 1 := by
  by_contra! hw
  have hb := bounded_of_only_unit f hs hw
  have hi : ∀ i, padicNorm 2 (1 / f i) ≤ 1 := by
    apply bounded_of_only_unit _ ht
    intro i j hij he
    rw [padicNorm.div,padicNorm.div] at he
    have he' : padicNorm 2 (f i) = padicNorm 2 (f j) := by
      simpa only [padicNorm.one,one_div,inv_inj] using he
    rw [padicNorm.div,padicNorm.one,hw i j hij he',div_one]
  have hu (i : ι) : padicNorm 2 (f i) = 1 := by
    have hp := lt_of_le_of_ne (padicNorm.nonneg (p:=2) (f i))
      (padicNorm.ne_zero (h i)).symm
    have hle := hi i
    rw [padicNorm.div,padicNorm.one,div_le_iff₀ hp,one_mul] at hle
    exact le_antisymm (hb i) hle
  have hfalse := padicNorm.sum_lt' (s:=univ) (F:=fun i => 1-f i)
    (fun i _ => unit_gap (hu i)) (by norm_num)
  rw [hc,padicNorm.one] at hfalse
  exact lt_irrefl _ hfalse

theorem entry {N : ℕ} (h : Solves 5 N) :
    ∃ (p q : ℚ) (l : List ℚ), l.length = 3 ∧ Normal N (p::q::l) ∧
      padicNorm 2 p = padicNorm 2 q ∧ padicNorm 2 p ≠ 1 := by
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
  have hc : ∑ i, (1-f i) = 1 := by
    rw [sum_sub_distrib,hs,sum_const,card_univ,Fintype.card_fin]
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
  obtain ⟨i,j,hn,he,hne⟩ := collide f (fun i => (hf i).1.ne') hc
    (by rw [hs];exact_mod_cast padicNorm.of_nat (p:=2) 4)
    (by rw [ht];exact_mod_cast padicNorm.of_nat (p:=2) (5+N))
  let r := ((univ : Finset (Fin 5)).erase i).erase j
  let l := r.toList.map f
  have hj : j ∈ (univ : Finset (Fin 5)).erase i := mem_erase.mpr ⟨hn.symm, mem_univ _⟩
  have hl : l.length = 3 := by
    rw [show l = r.toList.map f by rfl,List.length_map,length_toList]
    unfold r
    rw [card_erase_of_mem hj, card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
  refine ⟨f i,f j,l,hl,?_,he,hne⟩
  refine ⟨?_,?_,?_⟩
  · intro a' ha'
    simp only [List.mem_cons,l,List.mem_map] at ha'
    rcases ha' with h|h|⟨k,_,h⟩
    · exact h.symm ▸ hf i
    · exact h.symm ▸ hf j
    · exact h ▸ hf k
  · rw [List.sum_cons,List.sum_cons,List.length_cons,List.length_cons,hl]
    unfold l
    rw [sum_map_toList]
    unfold r
    rw [add_sum_erase _ f hj,add_sum_erase _ f (mem_univ i),hs]
    norm_num
  · rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.length_cons,List.length_cons,hl]
    unfold l
    rw [List.map_map,sum_map_toList]
    unfold r
    change 1 / f i + (1 / f j + ∑ k ∈ (univ.erase i).erase j, 1 / f k) = _
    rw [add_sum_erase _ (fun k => 1/f k) hj,add_sum_erase _ (fun k => 1/f k) (mem_univ i),ht]
    norm_num

end ReciprocalSums.Diophantine.Dyadic
