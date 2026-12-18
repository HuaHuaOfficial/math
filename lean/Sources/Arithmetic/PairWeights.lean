import AstraDetList
import AstraShortToMixed

/-! Exact line weights on the diagonal and the independent copy after
bilinear Cauchy-Schwarz, including conjugation of every copied weight. -/
open Finset
open scoped Classical ComplexConjugate BigOperators NumberField
noncomputable section
namespace AstraMean.GP
variable {ι : Type} {P : ℕ}

def single (B : List (Vector ι)) (w : Vector ι → ℤ → ℂ) (i : ι) :=
  B.map (fun b => (b i,w b))

def copied (B : List (Vector ι)) (w : Vector ι → ℤ → ℂ) (j : ι) :=
  B.map (fun b => (b j,fun n => conj (w b n)))

def lines (a : Vector ι) (B : List (Vector ι)) (w : Vector ι → ℤ → ℂ)
    (f : ZMod P → ℂ) (z : ι × ι) :=
  single B w z.1 ++ (a z.2, fun n => conj (period f n)) :: copied B w z.2

def oneSide (a : Vector ι) (B : List (Vector ι)) (w : Vector ι → ℤ → ℂ)
    (f : ZMod P → ℂ) (x : ℤ × ℤ) (i : ι) :=
  lineProd (single B w i) x * f (proj P (a i) x)

def corr (l : ℤ) (n : ℕ) (a : Vector ι) (B : List (Vector ι)) (w : Vector ι → ℤ → ℂ)
    (f : ZMod P → ℂ) (z : ι × ι) :=
  ‖𝔼 x ∈ square l n, oneSide a B w f x z.1 * conj (oneSide a B w f x z.2)‖

variable (a : Vector ι) (B : List (Vector ι)) (w : Vector ι → ℤ → ℂ) (f : ZMod P → ℂ)

theorem copied_conj (j : ι) (x : ℤ × ℤ) :
    lineProd (copied B w j) x = conj (lineProd (single B w j) x) := by
  induction B with
  | nil => simp [lineProd,single,copied]
  | cons b B ih =>
    change conj (w b (dot (b j) x)) * lineProd (copied B w j) x =
      conj (w b (dot (b j) x) * lineProd (single B w j) x)
    rw [ih,map_mul]

theorem lines_corr (l : ℤ) (n : ℕ) (z : ι × ι) :
    corr l n a B w f z =
    ‖𝔼 x ∈ square l n, lineProd (lines a B w f z) x * f (proj P (a z.1) x)‖ := by
  refine congrArg norm (expect_congr rfl (fun x _ => ?_))
  have hl : lineProd (lines a B w f z) x = lineProd (single B w z.1) x *
      (conj (f (proj P (a z.2) x)) * lineProd (copied B w z.2) x) := by
    simp only [lines,lineProd,List.map_append,List.prod_append,List.map_cons,List.prod_cons]
    rfl
  rw [hl,copied_conj,oneSide,oneSide,map_mul]
  ring

theorem lines_det (z : ι × ι) :
    (lines a B w f z).map (fun t => det (a z.1) t.1) =
    (detList a B).map (fun d => d z) := by
  simp only [lines,single,copied,detList,List.map_append,List.map_map,List.map_cons]
  rfl

theorem lines_length (z : ι × ι) : (lines a B w f z).length = 2*B.length+1 := by
  simp [lines,single,copied,two_mul,add_assoc]

theorem lines_bound (hw : ∀ b ∈ B, OneBound (w b)) (hf : OneBound f)
    (z : ι × ι) : ∀ t ∈ lines a B w f z, OneBound t.2 := by
  intro t ht
  rcases List.mem_append.mp ht with h|h
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    exact hw b hb
  rcases List.mem_cons.mp h with he|h
  · subst t
    intro x
    exact (RCLike.norm_conj _).le.trans (hf _)
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
  intro x
  exact (RCLike.norm_conj _).le.trans (hw b hb _)

theorem lines_height {U : Finset ι} {J : ℕ} (z : ι × ι) (hz : z ∈ U ×ˢ U)
    (h : ∀ b ∈ a :: B, ∀ i ∈ U, height (b i) ≤ J) :
    ∀ t ∈ lines a B w f z, height t.1 ≤ J := by
  obtain ⟨hi,hj⟩ := mem_product.mp hz
  intro t ht
  rcases List.mem_append.mp ht with h1|h1
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h1
    exact h b (List.mem_cons_of_mem _ hb) _ hi
  rcases List.mem_cons.mp h1 with he|h1
  · subst t
    exact h a (List.mem_cons_self ..) _ hj
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h1
  exact h b (List.mem_cons_of_mem _ hb) _ hj

theorem corr_le (hw : ∀ b ∈ B, OneBound (w b)) (hf : OneBound f)
    (l : ℤ) {n : ℕ} (hn : 0 < n) (z : ι × ι) : corr l n a B w f z ≤ 1 := by
  rw [lines_corr]
  have h := (line_factored _ (lines_bound a B w f hw hf z)).oneBound
  exact avg_le_one _ (square_nonempty l hn) _ (fun x _ =>
    h.mul (b := fun x => f (proj P (a z.1) x)) (fun _ => hf _) x)

end AstraMean.GP
#check AstraMean.GP.lines_corr
#check AstraMean.GP.lines_det
#print axioms AstraMean.GP.lines_corr
#print axioms AstraMean.GP.lines_det
#print axioms AstraMean.GP.lines_height
#print axioms AstraMean.GP.corr_le
