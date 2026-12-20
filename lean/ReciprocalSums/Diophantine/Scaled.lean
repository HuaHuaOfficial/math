import ReciprocalSums.Diophantine.Grid

/-! The existence-only scaled prime statement and its exact interface to
    the rational homogeneous descent. No analytic selection is postulated. -/
namespace ReciprocalSums.Diophantine.Scaled
open ReciprocalSums.Diophantine.Plan ReciprocalSums.Diophantine.Grid ReciprocalSums.Diophantine.Cell ReciprocalSums.Diophantine.Parity ReciprocalSums.Diophantine.Residue ReciprocalSums.Diophantine.Selected ReciprocalSums.Diophantine.Cover
variable {K M k d Q N a b X Y U V W R p q : ℕ} {ε : ℚ}

def ratio (Q W U V : ℕ) : ℚ := ((Q*W:ℕ):ℚ)/((U*V:ℕ):ℚ)

/-- The integer P chart uses x=2Md²X, y=Y. Its normalized forms are
    X, Y, U=x−Y, V=kY−d²X and W=(UV−16d²XY)/Q. -/
structure Admissible (K M k d Q N a b : ℕ) : Prop where
  low : 32≤K
  four : 4∣K
  weight : K=2*M*k
  d0 : d≠0
  N0 : N≠0
  qfree : Squarefree Q
  support : ∀ r : ℕ, r.Prime → r∣2*d*Q*old K → r∣N
  localData : ∀ X Y : ℕ, X ≡ a [MOD N^3] → Y ≡ b [MOD N^3] →
    ∀ r : ℕ, r.Prime → r∣N → AtPrime M k d Q X Y r

structure Selected (M k d Q N a b : ℕ) (ε : ℚ) (X Y U V W : ℕ) : Prop where
  xclass : X ≡ a [MOD N^3]
  yclass : Y ≡ b [MOD N^3]
  xp : X.Prime
  yp : Y.Prime
  up : U.Prime
  vp : V.Prime
  wp : W.Prime
  apart : [X,Y,U,V,W].Nodup
  outside : N.Coprime (X*Y*U*V*W)
  eu : U+Y=scale M d X
  ev : V+d^2*X=k*Y
  ew : Q*W+16*d^2*X*Y=U*V
  lower : 14*Y<scale M d X
  small : ratio Q W U V < ε

/-- A proposition to be proved, not an axiom. No asymptotic lower bound
    is required to use this input. -/
def PrimeSelectionScaled (K : ℕ) : Prop :=
  ∀ M k d Q N a b : ℕ, Admissible K M k d Q N a b →
    ∀ ε : ℚ, 0<ε → ∃ X Y U V W : ℕ, Selected M k d Q N a b ε X Y U V W

theorem admissible (h : Plan K R M k d p q Q)
    (hc : ∀ X Y : ℕ, X ≡ a [MOD (base d q Q)^3] → Y ≡ b [MOD (base d q Q)^3] →
       ∀ r : ℕ, r.Prime → r∣base d q Q → AtPrime M k d Q X Y r) :
    Admissible K M k d Q (base d q Q) a b := by
  refine ⟨h.low,h.four,h.weight,fun he => h.dOdd (he ▸ dvd_zero _),h.baseNZ,
    h.probes.free,?_,hc⟩
  intro r hr hd
  rcases hr.dvd_mul.mp hd with h' | h'
  · rcases hr.dvd_mul.mp h' with ht | ht
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ht _) _
    exact dvd_mul_of_dvd_right ht _
  exact dvd_mul_of_dvd_left (h.oldSupport r hr h') _

theorem Selected.frame (s : Selected M k d Q (base d q Q) a b ε X Y U V W)
    (h : Plan K R M k d p q Q) : Frame d X Y (Q*W) U V (ratio Q W U V) := by
  have hsep := s.apart
  simp at hsep
  have ho := s.outside
  simp only [Nat.coprime_mul_iff_right] at ho
  obtain ⟨⟨⟨⟨hx,hy⟩,hu⟩,hv⟩,hw⟩ := ho
  have hn : 2∣base d q Q :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have hd : d∣base d q Q :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hq : Q∣base d q Q := dvd_mul_left _ _
  have huo := Nat.prime_two.coprime_iff_not_dvd.mp (hu.of_dvd_left hn)
  have hvo := Nat.prime_two.coprime_iff_not_dvd.mp (hv.of_dvd_left hn)
  refine ⟨s.up,s.vp,fun he => huo (he ▸ dvd_refl _),fun he => hvo (he ▸ dvd_refl _),?_,?_,
    Nat.squarefree_mul_iff.mpr ⟨hw.of_dvd_left hq,h.probes.free,s.wp.squarefree⟩,
    Nat.squarefree_mul_iff.mpr ⟨(Nat.coprime_primes s.up s.vp).mpr (by tauto),
      s.up.squarefree,s.vp.squarefree⟩,?_,?_,rfl,?_⟩
  · rw [Nat.prime_two.dvd_mul,Nat.prime_two.dvd_mul]
    exact not_or.mpr ⟨not_or.mpr ⟨h.dOdd,Nat.prime_two.coprime_iff_not_dvd.mp
      (hx.of_dvd_left hn)⟩,Nat.prime_two.coprime_iff_not_dvd.mp (hy.of_dvd_left hn)⟩
  · rw [Nat.prime_two.dvd_mul]
    exact not_or.mpr ⟨h.probes.odd,Nat.prime_two.coprime_iff_not_dvd.mp (hw.of_dvd_left hn)⟩
  · apply Nat.coprime_mul_iff_left.mpr
    refine ⟨Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_right.mpr
      ⟨hu.of_dvd_left hd,hv.of_dvd_left hd⟩,Nat.coprime_mul_iff_right.mpr ⟨?_,?_⟩⟩,
      Nat.coprime_mul_iff_right.mpr ⟨?_,?_⟩⟩
    · exact (Nat.coprime_primes s.xp s.up).mpr (by tauto)
    · exact (Nat.coprime_primes s.xp s.vp).mpr (by tauto)
    · exact (Nat.coprime_primes s.yp s.up).mpr (by tauto)
    · exact (Nat.coprime_primes s.yp s.vp).mpr (by tauto)
  · rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right]
    exact ⟨⟨hu.of_dvd_left hq,hv.of_dvd_left hq⟩,
      (Nat.coprime_primes s.wp s.up).mpr (by tauto),(Nat.coprime_primes s.wp s.vp).mpr (by tauto)⟩
  have he : ((Q*W:ℕ):ℚ)+((16*d^2*X*Y:ℕ):ℚ)=((U*V:ℕ):ℚ) := by exact_mod_cast s.ew
  have hnz : ((U*V:ℕ):ℚ)≠0 := by exact_mod_cast mul_ne_zero s.up.ne_zero s.vp.ne_zero
  unfold ratio
  field_simp
  linarith

theorem Selected.input (s : Selected M k d Q (base d q Q) a b ε X Y U V W)
    (h : Plan K R M k d p q Q) (hy : YData K R M d (base d q Q) Y p)
    (hm : ∀ r : ℕ, r.Prime → r∣Q → Mark M d X Y r) :
    Input d X Y Q W U V R K M k (ratio Q W U V) := by
  have h8 := h.shift.h8
  have hK := h.low
  exact ⟨s.frame h,s.xp,s.yp,s.wp,h.weight,by omega,h.mdiv,h.hdiv,by omega,
    hy.y8,hy.yM,hy.yH,h.shift.shift,s.eu,s.ev,fun r hr => hm r hr.out⟩

/-- Exact consequence for the same global μ and the same rational class c.
    The only input in this implication is the specified prime selection. -/
theorem frontier_of_selection (hk : 32≤K) (h4 : 4∣K)
    (hs : PrimeSelectionScaled K) (he : 0<ε) :
    ∃ t m c : ℚ, 14<t ∧ t<K ∧ 0 < m ∧ m<1 ∧ m<ε ∧ (1-m)*(t-1)*(K-t)=16*t ∧
    c<0 ∧ Every m 1 c ∧ Finite (Classes m) ∧ Nat.card (Classes m)=8 ∧
    (Cover m 1 c ↔ ∃ x y : ℚ, x<0 ∧ y^2=x*(x^2+2*(1+m)*x+(1-m)^2)) ∧
    (Cover m 1 c ↔ ∀ u v : ℚ, u≠0 → v≠0 → Every m u v → Cover m u v) := by
  obtain ⟨R,M,k,d,p,q,Q,a,b,h,hc⟩ := uniform_cells hk h4
  have ht := admissible (a:=a) (b:=b) h (fun X Y hx hy => (hc X Y hx hy).2.1)
  obtain ⟨X,Y,U,V,W,s⟩ := hs _ _ _ _ _ _ _ ht ε he
  obtain ⟨hy,-,hm⟩ := hc X Y s.xclass s.yclass
  have hi := s.input h hy hm
  have h₁₄ : 13*Y<U := by have := s.lower;have := s.eu;omega
  obtain ⟨t,c,hl,hr,hpos,hsmall,hrest⟩ := hi.frontier h.probes h₁₄ s.small
  exact ⟨t,ratio Q W U V,c,hl,hr,hpos,hi.f.positive.2,hsmall,hrest⟩

end ReciprocalSums.Diophantine.Scaled
