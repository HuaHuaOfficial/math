import AstraCTLegendre

/-!
# Colliot-Thélène–Skorobogatov on the actual selected curves

The sole external input of this arithmetic step is Corollary 1.3(ii).
The full finite Selmer group and the two-torsion subgroup are computed
by the already formalized descent.  No BSD or corank hypothesis is added.
-/
noncomputable section
namespace G5.CTSk
open DotsCurve DotsCover
open scoped Classical
variable {K : ℕ} {ε m : ℚ}

theorem at_presentation (ct : Corollary13ii) (p : ℕ) [Fact p.Prime]
    {W : WeierstrassCurve.Affine ℚ} (P : Presentation W) (he : W.IsElliptic) :
    Module.rank (ZMod p) (sel P p) ≤ Module.rank (ZMod p) (rationalTorsion W p) + 1 →
    Subsingleton (shaP P p) ∧
      Module.rank ℤ W.Point + Module.rank (ZMod p) (rationalTorsion W p) =
        Module.rank (ZMod p) (sel P p) := by
  have h : P = canonical W := (canonical_eq P).symm
  subst P
  exact ct p W he

theorem sample_conclusions (ct : Corollary13ii) (s : Sample K ε m) :
    Subsingleton (AstraSelmer.ShaTwo m) ∧ Module.rank ℤ (Points m) + 2 = 3 := by
  obtain ⟨hp,hq,-⟩ := s.gates
  obtain ⟨hs,ht⟩ := sample_dimensions m s
  have h := at_presentation ct 2 (legendre m) (elliptic hp.ne' hq.ne)
  rw [hs,ht] at h
  obtain ⟨hz,hr⟩ := h (by norm_num)
  exact ⟨(legendre_sha_two m).surjective.subsingleton,hr⟩

theorem sample_negative (ct : Corollary13ii) (s : Sample K ε m) : HasNegativeX m := by
  obtain ⟨hp,hq,-,hm,hl,-,⟨b,hb,he⟩,-,h8,-⟩ := s.gates
  exact (AstraSelmer.negative_iff_sha hp.ne' hq hm hl h8 hb he).mpr
    (sample_conclusions ct s).1

theorem sample_sha_rank (ct : Corollary13ii) (s : Sample K ε m) :
    Subsingleton (AstraSelmer.ShaTwo m) ∧ Module.finrank ℤ (Points m) = 1 := by
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,hn,-⟩ := s.gates
  exact ⟨(sample_conclusions ct s).1,hn.mp (sample_negative ct s)⟩

theorem sample_rank (ct : Corollary13ii) : SampleRank := by
  intro K ε m s
  rw [(sample_sha_rank ct s).2]
  exact Nat.zero_lt_one

theorem sample_point (ct : Corollary13ii) (s : Sample K ε m) :
    ∃ t x y : ℚ, 14<t ∧ t<K ∧ 0 < m ∧ m<ε ∧ (1-m)*(t-1)*(K-t)=16*t ∧
      x<0 ∧ y^2=x*(x^2+2*(1+m)*x+(1-m)^2) := by
  obtain ⟨hp,-,hε,-,-,⟨t,hl,hr,ht⟩,-⟩ := s.gates
  obtain ⟨x,y,hx,hxy⟩ := sample_negative ct s
  exact ⟨t,x,y,hl,hr,hp,hε,ht,hx,hxy⟩

end G5.CTSk
#print axioms G5.CTSk.sample_conclusions
#print axioms G5.CTSk.sample_negative
#print axioms G5.CTSk.sample_sha_rank
#print axioms G5.CTSk.sample_rank
#print axioms G5.CTSk.sample_point
