import DotsCrossGrid
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.LinearCombination

/-! Avoiding six lines and a conic in one residue field, optionally
    with a prescribed nonzero quadratic character of an affine form.
    No search or enumeration of primes or parameters occurs here. -/
namespace DotsLift.CrossPrime
open scoped NumberTheorySymbols
open Finset
set_option autoImplicit false
set_option maxHeartbeats 600000

private theorem two_roots {F : Type*} [Field F] (a b c : F)
    (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∃ x y : F, ∀ z : F, a*z^2+b*z+c=0 → z=x ∨ z=y := by
  by_cases hz : ∃ z : F, a*z^2+b*z+c=0
  · obtain ⟨x,hx⟩ := hz
    refine ⟨x,-b/a-x,?_⟩
    intro z he
    have hs : (z-x)*(a*(z+x)+b)=0 := by linear_combination he - hx
    rcases mul_eq_zero.mp hs with hs|hs
    · exact Or.inl (sub_eq_zero.mp hs)
    right
    have ha : a ≠ 0 := by
      intro ha
      have hb : b = 0 := by simpa only [ha,zero_mul,zero_add] using hs
      have hc : c = 0 := by simpa only [ha,hb,zero_mul,zero_add] using hx
      exact h.elim (fun d => d ha) (fun d => d.elim (fun r => r hb) (fun r => r hc))
    rw [eq_sub_iff_add_eq,eq_div_iff ha]
    linear_combination hs
  · exact ⟨0,0,fun z h => (hz ⟨z,h⟩).elim⟩

variable {p : ℕ} [Fact p.Prime]

structure Living (f : Forms 6) (p : ℕ) : Prop where
  lines : ∀ j, (f.left j : ZMod p) ≠ 0 ∨ (f.right j : ZMod p) ≠ 0
  conic : (f.a:ZMod p) ≠ 0 ∨ (f.b:ZMod p) ≠ 0 ∨ (f.c:ZMod p) ≠ 0

theorem Living.avoids {f : Forms 6} (h : Living f p) :
    ∃ S : Finset (ZMod p), S.card ≤ 8 ∧
      ∀ z ∉ S, ∀ j, V f z 1 j ≠ 0 := by
  obtain ⟨x,y,hxy⟩ := two_roots _ _ _ h.conic
  let t := fun j : Fin 6 => -(f.right j:ZMod p)/(f.left j:ZMod p)
  let T := univ.image t
  refine ⟨insert x (insert y T),?_,?_⟩
  · have hT : T.card ≤ 6 :=
      (card_image_le (s:=univ) (f:=t)).trans (by simp)
    exact (card_insert_le x _).trans (Nat.succ_le_succ
      ((card_insert_le y _).trans (Nat.succ_le_succ hT)))
  intro z hz j he
  apply hz
  rcases j with _|i
  · rcases hxy z (by simpa only [V,mul_one,one_pow] using he) with rfl|rfl <;> simp
  · have hd : (f.left i:ZMod p) * z + (f.right i:ZMod p) = 0 :=
      by simpa only [V,mul_one] using he
    have h₀ : (f.left i:ZMod p) ≠ 0 := by
      intro e
      exact (h.lines i).resolve_left (not_not.mpr e) (by simpa only [e,zero_mul,zero_add] using hd)
    have hv : z = t i := by
      change z = -(f.right i:ZMod p)/(f.left i:ZMod p)
      rw [eq_div_iff h₀,mul_comm]
      linear_combination hd
    exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr
      (mem_image.mpr ⟨i,mem_univ _,hv.symm⟩))))

theorem Living.point {f : Forms 6} (h : Living f p) (hp : 8 < p) :
    ∃ z : ZMod p, ∀ j, V f z 1 j ≠ 0 := by
  obtain ⟨S,hn,hs⟩ := h.avoids
  have hu : S.card < (univ : Finset (ZMod p)).card := by
    rw [card_univ,ZMod.card]; omega
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card hu
  exact ⟨z,hs _ hz⟩

theorem pick_char (hp : p ≠ 2) {i : ℤ} (hi : PM i) :
    ∃ g : ZMod p, g ≠ 0 ∧ quadraticChar (ZMod p) g = i := by
  rcases hi with rfl|rfl
  · exact ⟨1,one_ne_zero,map_one _⟩
  obtain ⟨g,hg⟩ := quadraticChar_exists_neg_one
    (show ringChar (ZMod p) ≠ 2 by rwa [ZMod.ringChar_zmod_n])
  refine ⟨g,?_,hg⟩
  intro h
  rw [quadraticChar_eq_zero_iff.mpr h] at hg
  omega

private theorem small_nat (hp : 43 < p) {i : ℕ} (hi : 0 < i) (hj : i ≤ 18) :
    (i : ZMod p) ≠ 0 := by
  intro he
  have h₀ := (ZMod.natCast_eq_natCast_iff' i 0 p).mp (by simpa using he)
  rw [Nat.mod_eq_of_lt (by omega : i < p),Nat.zero_mod] at h₀
  omega

private def short (p : ℕ) (i : Fin 9) : ZMod p := ((i.val+1:ℕ):ZMod p)

private theorem distinct_sq (hp : 43 < p) :
    Function.Injective (fun i : Fin 9 => (short p i)^2) := by
  intro i j h
  change short p i ^ 2 = short p j ^ 2 at h
  have hh : (short p i-short p j)*(short p i+short p j)=0 := by
    rw [mul_comm,← sq_sub_sq, h,sub_self]
  rcases mul_eq_zero.mp hh with hh|hh
  · have he := (ZMod.natCast_eq_natCast_iff' (i.val+1) (j.val+1) p).mp (sub_eq_zero.mp hh)
    rw [Nat.mod_eq_of_lt (by omega : i.val+1 < p),Nat.mod_eq_of_lt (by omega : j.val+1 < p)] at he
    apply Fin.ext
    omega
  · exact (small_nat hp (i:=i.val+1+(j.val+1)) (by omega) (by omega)
      (by rw [Nat.cast_add]; exact hh)).elim

theorem Living.affine {f : Forms 6} (h : Living f p) (hp : 43 < p)
    (A B : ZMod p) (hA : A ≠ 0) {i : ℤ} (hi : PM i) :
    ∃ z : ZMod p, (∀ j, V f z 1 j ≠ 0) ∧ quadraticChar (ZMod p) (A*z+B) = i := by
  obtain ⟨S,hs,hgood⟩ := h.avoids
  obtain ⟨g,hg,hgc⟩ := pick_char (p:=p) (by omega) hi
  let Φ := fun j : Fin 9 => (g * (short p j)^2-B) / A
  have hv : ∀ j, A*Φ j+B=g*(short p j)^2 := by
    intro j
    rw [show Φ j = (g * (short p j)^2-B) / A from rfl,
      mul_div_cancel₀ _ hA,sub_add_cancel]
  have hinj : Function.Injective Φ := by
    intro j k h
    exact distinct_sq hp (mul_left_cancel₀ hg (by rw [← hv,← hv,h]))
  have bound : S.card < (univ.image Φ).card := by
    rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin]
    omega
  obtain ⟨z,hz,hout⟩ := exists_mem_notMem_of_card_lt_card bound
  obtain ⟨j,_,rfl⟩ := mem_image.mp hz
  have hj : short p j ≠ 0 := small_nat hp (i:=j.val+1) (by omega) (by omega)
  exact ⟨_,hgood _ hout,by rw [hv,map_mul,hgc,quadraticChar_sq_one' hj,mul_one]⟩

theorem shaped {f : Forms 6} {z y : ZMod p} (hy : y ≠ 0)
    (hz : ∀ j, V f z 1 j ≠ 0) : ∀ j, V f (z*y) y j ≠ 0 := by
  rintro (_|i)
  · have he : V f (z*y) y none = V f z 1 none * y^2 := by simp only [V]; ring
    rw [he]; exact mul_ne_zero (hz _) (pow_ne_zero _ hy)
  · have he : V f (z*y) y (some i) = V f z 1 (some i) * y := by simp only [V]; ring
    rw [he]; exact mul_ne_zero (hz _) hy

#print axioms Living.point
#print axioms Living.affine
#print axioms shaped
end DotsLift.CrossPrime