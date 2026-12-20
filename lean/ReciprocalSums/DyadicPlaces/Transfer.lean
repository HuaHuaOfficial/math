import ReciprocalSums.DyadicPlaces.Receive

/-! Passing from tagged rational triples to any interior test-coordinate:
one compact closure, no subdivision of an interval. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ReciprocalSums.Diophantine.Dyadic
local notation "d₂" => padicNorm 2
variable {S T a b c u : ℚ}

theorem closed_transfer {P : Set ℝ} (hP : IsClosed P) (h : Shape S T a b c)
    (t : Tags a b c) (h4 : S≤4) (hu : 1<T*u) (hu' : u<S) (hd : 0<disc S T u)
    (keep : ∀ p q z : ℚ, Shape S T p q z → Tags p q z → d₂ q=d₂ b → (z:ℝ) ∈ P) :
    (u:ℝ) ∈ P := by
  let x := absc S T c
  let k := S*T
  let w := absc S T u
  obtain ⟨hk,hx,-,-,⟨y,hy⟩,big⟩ := absc_tag h t
  obtain ⟨η,hη,hη',hR⟩ := rational_recover h t h4
  obtain ⟨_,ht,_,_⟩ := h.positive t.ha t.hb t.hc
  have hw : w < 0 := div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hu')) (sub_pos.mpr hu)
  have h₁ : 0 ≤ ca k := by unfold ca k;nlinarith
  have h₂ : 1 ≤ cb k := by unfold cb k;linarith
  obtain ⟨Y,hY⟩ := oval_reach h₁ h₂ hy hx big hη hη' (t:=(w:ℝ))
    (by exact_mod_cast absc_good ht hu hd.le)
  let f : ℝ × ℝ → ℝ := fun p => (4*((S:ℝ)*T)-p.1)/((T:ℝ)*(4+|p.1|))
  have hf : Continuous f := by
    have ht' : 0 < (T:ℝ) := by exact_mod_cast ht
    unfold f
    have hn : Continuous (fun p : ℝ × ℝ => 4*((S:ℝ)*T)-p.1) := by fun_prop
    have he : Continuous (fun p : ℝ × ℝ => (T:ℝ)*(4+|p.1|)) := by fun_prop
    exact hn.div he (fun p => by positivity)
  have hfq (X : ℚ) (H : X<0) (Y : ℝ) : f ((X:ℝ),Y)=(readZ S T X:ℝ) := by
    dsimp [f,readZ]
    rw [abs_of_neg (by exact_mod_cast H : (X:ℝ)<0)]
    push_cast
    rw [sub_eq_add_neg (4:ℝ) (X:ℝ)]
  let C := {p : ℝ × ℝ | disc (S:ℝ) T (f p) ≤ 0} ∪ f ⁻¹' P
  have hC : IsClosed C := by
    unfold C disc
    exact (isClosed_le (by fun_prop) (by fun_prop)).union (hP.preimage hf)
  have sub : oval (ca k) (cb k) x η ⊆ C := by
    rintro _ ⟨X,Z,hXZ,hX,hclose,rfl⟩
    rw [Set.mem_union,Set.mem_ofPred_eq,Set.mem_preimage,hfq X hX]
    apply or_iff_not_imp_left.mpr
    intro hnot
    have hdisc : 0 < disc S T (readZ S T X) := by
      have hh := lt_of_not_ge hnot
      unfold disc at *
      exact_mod_cast hh
    obtain ⟨p,q,hsh,t',he⟩ := hR X Z hXZ hX hclose hdisc
    exact keep p q _ hsh t' he
  have hW : readZ S T w=u := by
    have hw' : (T*u-1)*w=4*T*(u-S) := mul_div_cancel₀ _ (by linarith)
    apply (div_eq_iff (by exact mul_ne_zero ht.ne' (show (4:ℚ)-w≠0 by linarith))).mpr
    linarith
  have hsub := closure_minimal sub hC hY
  rw [Set.mem_union,Set.mem_ofPred_eq,Set.mem_preimage,hfq w hw,hW] at hsub
  exact hsub.resolve_left (not_le.mpr (by unfold disc;unfold disc at hd;exact_mod_cast hd))

end ReciprocalSums.Diophantine.Dyadic
