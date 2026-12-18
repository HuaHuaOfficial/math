import DotsAlternating

/-! A narrow receiver at the actual arithmetic family. Neither an ambient
perfect pairing nor a statement about all Legendre curves is required by
this route. The remaining rank input is an open arithmetic task. -/
namespace DotsCurve
open DotsCover DotsPlan DotsGrid DotsCell DotsResidue DotsSelected
open DotsScaled DotsTerminal Reciprocal
variable {K : ℕ} {ε m : ℚ}

/-- The exact same five primes and old residue data from uniform_cells.
    No point, rank, or abstract Selmer premise is part of the sample. -/
def Sample (K : ℕ) (ε m : ℚ) : Prop :=
  ∃ R M k d p q Q a b X Y U V W : ℕ, Plan K R M k d p q Q ∧
    Selected M k d Q (base d q Q) a b ε X Y U V W ∧
    YData K R M d (base d q Q) Y p ∧
    (∀ r : ℕ, r.Prime → r∣Q → Mark M d X Y r) ∧ m=ratio Q W U V

theorem sample_of_selection (hk : 32≤K) (h4 : 4∣K)
    (hs : PrimeSelectionScaled K) (he : 0<ε) : ∃ m, Sample K ε m := by
  obtain ⟨R,M,k,d,p,q,Q,a,b,h,hc⟩ := uniform_cells hk h4
  have ht := admissible (a:=a) (b:=b) h (fun X Y hx hy => (hc X Y hx hy).2.1)
  obtain ⟨X,Y,U,V,W,s⟩ := hs _ _ _ _ _ _ _ ht ε he
  obtain ⟨hy,-,hm⟩ := hc X Y s.xclass s.yclass
  exact ⟨_,R,M,k,d,p,q,Q,a,b,X,Y,U,V,W,h,s,hy,hm,rfl⟩

theorem Sample.gates (h : Sample K ε m) :
    0 < m ∧ m<1 ∧ m<ε ∧ ¬IsSquare m ∧ ¬IsSquare (1-m) ∧
      (∃ t : ℚ, 14<t ∧ t<K ∧ (1-m)*(t-1)*(K-t)=16*t) ∧
      (∃ c : ℚ, c<0 ∧ Every m 1 c) ∧ Finite (Classes m) ∧ Nat.card (Classes m)=8 ∧
      Nat.card (byTwo (Points m)).ker=4 ∧ AddGroup.FG (Points m) ∧
      Module.finrank ℤ (Points m)≤1 ∧
      (HasNegativeX m ↔ Module.finrank ℤ (Points m)=1) ∧
      (Module.finrank ℤ (Points m)=1 ↔ ∃ P : Points m, ¬IsOfFinAddOrder P) ∧
      (Module.finrank ℤ (Points m)=1 ↔ SplitHasse m) := by
  obtain ⟨R,M,k,d,p,q,Q,a,b,X,Y,U,V,W,plan,s,hy,hm,rfl⟩ := h
  have i := s.input plan hy hm
  have h₁₄ : 13*Y<U := by have := s.lower;have := s.eu;omega
  obtain ⟨t,-,hl,hr,ht⟩ := i.shape h₁₄
  obtain ⟨c,hc,hv,hf,h8,hg,hu,-,hrest⟩ := selected_equivalences i plan.probes
  obtain ⟨hp,hq⟩ := i.f.positive
  exact ⟨hp,hq,s.small,i.f.nonsquare.1,i.f.nonsquare.2,⟨t,hl,hr,ht⟩,⟨c,hc,hv⟩,
    hf,h8,kernel_card hp.ne' hq.ne,hg,hu,hrest⟩

/-- One non-torsion point is enough, with no coordinates prescribed.
    This proposition is not asserted unconditionally. -/
def SampleRank : Prop :=
  ∀ (K : ℕ) (ε m : ℚ), Sample K ε m → 0 < Module.finrank ℤ (Points m)

theorem sample_rank_of_nontorsion
    (hn : ∀ (K : ℕ) (ε m : ℚ), Sample K ε m → ∃ P : Points m, ¬IsOfFinAddOrder P) :
    SampleRank := by
  intro K ε m h
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,he,-⟩ := h.gates
  rw [he.mpr (hn K ε m h)]
  exact Nat.zero_lt_one

theorem sample_rank_of_split (hs : ∀ (K : ℕ) (ε m : ℚ), Sample K ε m → SplitHasse m) :
    SampleRank := by
  intro K ε m h
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,he⟩ := h.gates
  rw [he.mpr (hs K ε m h)]
  exact Nat.zero_lt_one

/-- The direct low-rank route may simply supply the genuine rank-one
    conclusion from the two group counts; a separate pairing is optional. -/
theorem sample_rank_of_counts
    (h : ∀ m : ℚ, 0 < m → m<1 → ¬IsSquare m → ¬IsSquare (1-m) →
      Finite (Classes m) → Nat.card (Classes m)=8 →
      Nat.card (byTwo (Points m)).ker=4 → 0 < Module.finrank ℤ (Points m)) :
    SampleRank := by
  intro K ε m s
  obtain ⟨hp,hq,-,hm,hl,-,-,hf,h8,h4,-⟩ := s.gates
  exact h m hp hq hm hl hf h8 h4

theorem Sample.get_point (h : Sample K ε m) (hrank : 0 < Module.finrank ℤ (Points m)) :
    ∃ t x y : ℚ, 14<t ∧ t<K ∧ 0 < m ∧ m<ε ∧ (1-m)*(t-1)*(K-t)=16*t ∧
      x<0 ∧ y^2=x*(x^2+2*(1+m)*x+(1-m)^2) := by
  obtain ⟨hp,-,hε,-,-,⟨t,hl,hr,ht⟩,-,-,-,-,-,hu,he,-⟩ := h.gates
  obtain ⟨x,y,hx,hxy⟩ := he.mpr (le_antisymm hu hrank)
  exact ⟨t,x,y,hl,hr,hp,hε,ht,hx,hxy⟩

theorem point_input_of_sample_rank (hs : AllPrimeSelections) (hr : SampleRank) :
    PointInput := by
  intro N hN ε he
  let K : ℕ := 4*(N+5)
  have hk : 32≤K := by unfold K;omega
  have hd : 4∣K := dvd_mul_right _ _
  obtain ⟨m,s⟩ := sample_of_selection hk hd (hs K hk hd) he
  obtain ⟨t,x,y,h⟩ := s.get_point (hr K ε m s)
  rw [show 4*((N:ℚ)+5)=(K:ℚ) by unfold K;push_cast;rfl]
  exact ⟨t,m,x,y,h⟩

theorem threshold_of_sample_rank (hs : AllPrimeSelections) (hr : SampleRank) :
    IsLeast {g : ℕ | Universal g} 5 :=
  threshold_five_of_points (point_input_of_sample_rank hs hr)

theorem five_of_sample_rank (hs : AllPrimeSelections) (hr : SampleRank) :
    ∀ N : ℕ, N ≥ 2 →
    ∃ a b c d e : ℕ,
      a > 0 ∧ b > 0 ∧ c > 0 ∧ d > 0 ∧ e > 0 ∧
      (a : ℚ) / (b + c + d + e) +
      (b : ℚ) / (a + c + d + e) +
      (c : ℚ) / (a + b + d + e) +
      (d : ℚ) / (a + b + c + e) +
      (e : ℚ) / (a + b + c + d) = (N : ℚ) :=
  five_of_universal (threshold_upper_of_points (point_input_of_sample_rank hs hr))

end DotsCurve
#print axioms DotsCurve.sample_of_selection
#print axioms DotsCurve.Sample.gates
#print axioms DotsCurve.sample_rank_of_nontorsion
#print axioms DotsCurve.sample_rank_of_split
#print axioms DotsCurve.sample_rank_of_counts
#print axioms DotsCurve.Sample.get_point
#print axioms DotsCurve.point_input_of_sample_rank
#print axioms DotsCurve.threshold_of_sample_rank
#print axioms DotsCurve.five_of_sample_rank
