import AstraLink

/-! Quantitative duplication of one direction in an indexed system of
finite Gowers--Peluse moments, with exact power and no boundary factors. -/
open Finset
open scoped BigOperators ComplexConjugate Classical
noncomputable section
namespace AstraMean.GP
open Law
variable {G : Type} [AddCommGroup G] [Fintype G] {I : Type*}

def dual (A : Law G) (L : List (Law G)) (f : G → ℂ) (x : G) :=
  A.delta.avg (fun t => face L f t x)

theorem link_formula (A B : Law G) (L R : List (Law G)) (f : G → ℂ) :
    (uniform G).avg (fun x => dual A L f x * conj (dual B R f x)) = link A B L R f := by
  simp_rw [dual,conj_avg,Law.avg_prod]
  rw [Law.swap (uniform G) A.delta]
  refine A.delta.congr fun t => ?_
  rw [Law.swap (uniform G) B.delta]
  exact B.delta.congr fun u => face_cross L R f t u

theorem average_as_norm (J : Law I) (A : I → Law G) (L : I → List (Law G)) (f : G → ℂ) :
    J.avg (fun i => moment (A i::L i) f) =
      ‖(uniform G).avg (fun x => f x * conj (J.avg (fun i => dual (A i) (L i) f x)))‖ := by
  have he : ((J.avg (fun i => moment (A i::L i) f) : ℝ) : ℂ) =
      (uniform G).avg (fun x => f x * conj (J.avg (fun i => dual (A i) (L i) f x))) := by
    rw [ofReal_avg]
    simp_rw [conj_avg,mul_avg]
    rw [Law.swap (uniform G) J]
    refine J.congr fun i => ?_
    rw [← raw_real _ (List.cons_ne_nil _ _),raw_as_face]
    rfl
  rw [← he,Complex.norm_real,Real.norm_of_nonneg]
  exact J.nonneg fun _ => norm_nonneg _

theorem average_cs (J : Law I) (A : I → Law G) (L : I → List (Law G))
    (f : G → ℂ) (hf : OneBound f) :
    (J.avg (fun i => moment (A i::L i) f))^2 ≤
      J.avg (fun i => J.avg (fun j => ‖link (A i) (A j) (L i) (L j) f‖)) := by
  let F := fun x => J.avg (fun i => dual (A i) (L i) f x)
  have ht : (((uniform G).avg (fun x => ‖F x‖^2) : ℝ) : ℂ) =
      J.avg (fun i => J.avg (fun j => link (A i) (A j) (L i) (L j) f)) := by
    rw [ofReal_avg]
    simp_rw [F,avg_square]
    rw [Law.swap (uniform G) J]
    refine J.congr fun i => ?_
    rw [Law.swap (uniform G) J]
    exact J.congr fun j => link_formula _ _ _ _ _
  have hcs : ‖(uniform G).avg (fun x => f x * conj (F x))‖^2 ≤
      (uniform G).avg (fun x => ‖conj (F x)‖^2) :=
    weighted_cs univ univ_nonempty f (fun x => conj (F x)) (fun _ _ => hf _)
  simp_rw [RCLike.norm_conj] at hcs
  rw [average_as_norm]
  refine hcs.trans ?_
  have hpos : 0 ≤ (uniform G).avg (fun x => ‖F x‖^2) := Law.nonneg _ fun _ => sq_nonneg _
  rw [← Real.norm_of_nonneg hpos,← Complex.norm_real,ht]
  exact (J.norm_le _).trans (J.mono fun _ => J.norm_le _)

/-- A finite-group version of the single-coordinate duplication in
    Green--Sawhney, Appendix B, Lemma B.3. All variables are sampled
    independently from their indicated finite laws. -/
theorem duplicate (J : Law I) (A : I → Law G) (L : I → List (Law G)) (s : ℕ)
    (hs : ∀ i, (L i).length = s) (f : G → ℂ) (hf : OneBound f) :
    (J.avg (fun i => moment (A i::L i) f))^(2^(2*s+1)) ≤
      J.avg (fun i => J.avg (fun j =>
        moment (((A i).convolve (A j))::(L i ++ L j)) f)) := by
  rw [pow_succ' (2:ℕ),pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (average_cs J A L f hf) (2^(2*s))).trans ?_
  refine (J.jensen _ _).trans (J.mono fun i => ?_)
  refine (J.jensen _ _).trans (J.mono fun j => ?_)
  simpa only [hs,two_mul] using link_le (A i) (A j) (L i) (L j) f hf

end AstraMean.GP
#check AstraMean.GP.duplicate
#print axioms AstraMean.GP.link_formula
#print axioms AstraMean.GP.average_cs
#print axioms AstraMean.GP.duplicate
