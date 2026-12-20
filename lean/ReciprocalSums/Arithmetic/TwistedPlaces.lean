import ReciprocalSums.Arithmetic.TwistedSymbol
import ReciprocalSums.QuadraticTwists.Good
import ReciprocalSums.QuadraticTwists.Odd

/-!
# Evaluation of the companion-twist symbol

At an old place the twisting factor is a square. At other good places
the two unit calculations suffice. At the chosen new place an odd
valuation gives the nontrivial value.
-/
noncomputable section
namespace ReciprocalSums.Arithmetic.Twisted
open ReciprocalSums.HilbertSymbols ReciprocalSums.TwistLocal
variable {p : ℕ} [hp : Fact p.Prime] {l m D u v : ℚ_[p]}

theorem local_old (he : l+m=1) (hl : l≠0) (hd : D≠0) (hs : IsSquare (-D))
    (hu : u≠0) (hv : v≠0) (hn : quadNorm l u v≠0) (hb : Local l m D u v) :
    test l (quadNorm l u v) u v=0 := by
  obtain ⟨x,y,hx,hy,hU,h,g⟩ := hb
  have hV : -2*D≠0 := mul_ne_zero (by norm_num) hd
  have hc := norm_over_x hn he h hy g
  rw [test_scaled hl hn hu hv hU hV g,swap_norm hl hx hn hc,old_test hl hx hd hU hs]

theorem local_good (ho : p≠2) (he : l+m=1) (hm : ‖m‖=1) (hl : ‖l‖=1)
    (hd : ‖D‖=1) (hu : u≠0) (hv : v≠0) (hn : quadNorm l u v≠0) (hb : Local l m D u v) :
    Even (quadNorm l u v).valuation ∧ test l (quadNorm l u v) u v=0 := by
  obtain ⟨x,y,hx,hy,hU,h,g⟩ := hb
  have hl₀ := norm_ne_zero_iff.mp (hl.trans_ne one_ne_zero)
  have hd₀ := norm_ne_zero_iff.mp (hd.trans_ne one_ne_zero)
  have hV : -2*D≠0 := mul_ne_zero (by norm_num) hd₀
  have hc := norm_over_x hn he h hy g
  obtain ⟨hχ,hb⟩ := good_case ho hm hl hd he hx hn hc h
  refine ⟨hχ,?_⟩
  have hel : Even l.valuation := (val_unit hl).symm ▸ Even.zero
  have heD : Even D.valuation := (val_unit hd).symm ▸ Even.zero
  have h₁ : H (l*quadNorm l u v) (x+D*l)=0 := by
    rcases hb with h'|h'
    · exact odd_even ho (by rw [Padic.valuation_mul hl₀ hn];exact hel.add hχ) h'
    exact square_left (mul_ne_zero hl₀ hn) h' _
  rw [test_scaled hl₀ hn hu hv hU hV g,test,show -2*(-2*D)=(2:ℚ_[p])^2*D by ring,
    mul_right _ (by norm_num : (2:ℚ_[p])^2≠0) hd₀,
    square_right _ (by norm_num : (2:ℚ_[p])^2≠0) (IsSquare.sq _),zero_add,
    odd_even ho hel hχ,h₁,odd_even ho hχ heD,zero_add,zero_add]

theorem local_new (ho : p≠2) (he : l+m=1) (hm : ‖m‖=1) (hl : ‖l‖=1)
    (hm₂ : IsSquare m) (hl₂ : IsSquare l)
    (ht : ∀ r : ℚ_[p], r^2=m → ¬IsSquare (2*(1+r)))
    (hu : u≠0) (hv : v≠0) (hn : quadNorm l u v≠0) (hb : Local l m p u v)
    (hχ : ¬Even (quadNorm l u v).valuation) :
    test l (quadNorm l u v) u v=1 := by
  obtain ⟨x,y,hx,hy,hU,h,g⟩ := hb
  have hl₀ := norm_ne_zero_iff.mp (hl.trans_ne one_ne_zero)
  have hd₀ : (p:ℚ_[p])≠0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hV : -2*(p:ℚ_[p])≠0 := mul_ne_zero (by norm_num) hd₀
  have hc := norm_over_x hn he h hy g
  have h₁ : ¬Even x.valuation := fun h => hχ (transport_even hx hn hc h)
  have hodd : Odd x.valuation := by
    rw [Int.odd_iff]
    rw [Int.even_iff] at h₁
    omega
  obtain ⟨hunit,hns⟩ := odd_case ho hm hl he hm₂ ht h hodd
  rw [test_scaled hl₀ hn hu hv hU hV g,swap_norm hl₀ hx hn hc,
    twist_test hl₀ hx hd₀ hU hl₂,odd_nonsquare ho hodd hunit hns]

end ReciprocalSums.Arithmetic.Twisted
