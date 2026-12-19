import ReciprocalSums.DyadicPlaces.Direct

/-! An elementary receiver accepting a written list of five distinct
positive rationals. No restrictions on the order of the list. -/
set_option autoImplicit false
namespace ReciprocalSums.Diophantine.Dyadic
open Reciprocal

lemma of_list {N : ℕ} (l : List ℚ) (hl : l.length=5) (hp : ∀ x∈l, 0<x)
    (hd : l.Nodup) (hs : l.sum=4) (ht : (l.map (fun z => 1/z)).sum=(N:ℚ)+5) :
    Solves 5 N := by
  let g := fun i : Fin 5 => l.get (Fin.cast hl.symm i)
  have ho : List.ofFn g = l := by
    unfold g
    rw [List.ofFn_congr hl.symm]
    exact List.ofFn_get l
  apply of_distinct g
  · exact fun i => hp _ (l.get_mem _)
  · rw [←ho,List.sum_ofFn] at hs
    exact hs
  · rw [←ho,List.map_ofFn,List.sum_ofFn] at ht
    exact ht
  · exact (List.nodup_ofFn.mp (by rwa [ho]))

lemma of_written {N : ℕ} {a b c d e : ℚ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hd : 0<d) (he : 0<e)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (hs : a+b+c+d+e = 4) (ht : 1/a+1/b+1/c+1/d+1/e = (N:ℚ)+5) :
    Solves 5 N := by
  apply of_list [a,b,c,d,e] rfl
  · simp [ha,hb,hc,hd,he]
  · simp [hab,hac,had,hae,hbc,hbd,hbe,hcd,hce,hde]
  · simp only [List.sum_cons,List.sum_nil]
    linarith
  · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    linarith

end ReciprocalSums.Diophantine.Dyadic
