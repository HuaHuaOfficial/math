import ReciprocalSums.ModularForms.CrossHGauge
import ReciprocalSums.ModularForms.CrossHOrbit
import ReciprocalSums.DescentCohomology.CTDock

/-! The same disk, odd sign, integral autocorrelation and moving-place
estimate, using the normalized change of the actual analytic coordinates. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.EllipticCurves.Center (cutGroup)
open ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.Tate CM.Dyadic
open CM.AxisPair.Ray (Law)
open CM.Return.Landing (Model newZ)
open ReciprocalSums.Selmer (Quad Cuts)
open ReciprocalSums.Frobenius (AA AbsoluteFrob)
open NumberField
open scoped Classical TensorProduct nonZeroDivisors

open CM.AxisPair CM.Return CM.QSeries.Jet Filter
open CM.AxisPair.Ray (cross same_fibre Siblings Down exponent_zero)
open ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.OnePlace IsLocalRing
namespace Ray
local notation "K₂" => ℂ_[2]
variable {χ:Quad ℚ} {p N n q r k j:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime]
    {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {a:ClassGroup (𝓞 W)→ℤ_[2]} {α β δ:ℚ} {M:Model}
    {D₀:ComplexFrame α β} {c:ℂ} {ιc:AA→+*ℂ}
    {ψ : cutGroup χ →* ReciprocalSums.OnePlace.Dyadic} {u:ℤ_[2]ˣ}
    {v : ℕ → cutGroup χ} {l : ℕ → ℕ}
    {σ:ℂ→+*K₂}

def SignedDisk (X:WithEis W p N q) (M:Model) (ιc:AA→+*ℂ) (σ:ℂ→+*K₂)
    (δ:ℚ) (G:Geom α β→+K₂) (a:ClassGroup (𝓞 W)→ℤ_[2]) (D:Fibre X.S.e X.o (n+1)) : Prop :=
  let Y := Triad.read ιc M α β ∘ D.genuine X.πN X.R
  (∀ j,Y (twin n j) = -Y j) ∧
  (∀ j,‖Triad.tag (σ.comp ιc) (δ:K₂) (Y j)‖≤1 ∧ ‖G (Y j)‖≤1) ∧
  (∃ b:ℕ→ℤ_[2], X.Marked b ∧
    ∃ τ:ℕ→CM.Disk (𝓞 W) (n+1) ≃ CM.Disk (𝓞 W) (n+1), Acts D X.πN X.R τ ∧
      (∀ r∈tame N,∀ j,coord a (τ r j)=coord a j + red (n+1) (-b r)) ∧
      ∀ j, ‖onDisk τ (Return.picked σ ∘ D.genuine X.πN X.R) j (tree (tame N).toList) -
         G (Y j)‖≤2/3) ∧
  ∃ b:ZMod (2^(n+1))→ℤ_[2],
    (∀t, algebraMap ℚ_[2] K₂ (b t:ℚ_[2]) = cross (coord a) (G ∘ Y) t) ∧
    ∀ (η:AddChar (ZMod (2^(n+1))) K₂) (ζ:AddChar (R (n+1)) K₂),
    η.IsPrimitive → ζ.IsPrimitive →
    (2:K₂)^(n+3)*paired η ζ a G Y = ∑t,η t * algebraMap ℚ_[2] K₂ (b t:ℚ_[2])

theorem signed_disk (F:ComplexFrame α β) (hα:α≠0) (hβ:β≠0) (hab:α≠β)
    (hp:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hs:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ))))
    (hu:∀x:𝓞 W,IsUnit x→x=1∨x= -1)
    (hN:1<N) (support:Series.Supports (E α β) N) (hm:Balanced α β)
    (hd:δ≠0) (hδ:‖(δ:ℚ_[2])‖≤1) (h:F.Match M N 0 δ)
    (hσ:∀ x, σ (X.o.i x)=incl (X.S.e x))
    (hc:(tame N).toList.prod^2 ∣ N)
    (ha:Labels (e:=X.S.e) (o:=X.o) X.R a)
    {b':cutGroup χ→ℤ_[2]} (law:∀g,Law ιc X.o X.S.e X.πN X.R a g (b' g))
    {G:Geom α β→+K₂} (hG:Calibrated (σ.comp ιc) δ G) :
    ∃ n₀:ℕ, ∀ n:ℕ, n₀≤n → ∀ D:Fibre X.S.e X.o (n+1), SignedDisk X M ιc σ δ G a D := by
  obtain ⟨b,hb⟩ := X.marked hu
  obtain ⟨_,_,hall⟩ := X.shifts hb hu
  have hf : Fans X.πN := by
    intro r hr
    obtain ⟨h,P,hP,_⟩ := hb r hr
    exact ⟨h,P,hP⟩
  obtain ⟨n₀,hn₀⟩ := F.read_odd (o:=X.o) (S:=X.S) (q:=q)
    hN hα hβ hab support hm hd hδ h hσ hp hf hu hc
  refine ⟨n₀,?_⟩
  intro n hn D
  obtain ⟨D',γ,τ',hact⟩ := hall (n+1)
  have heq := same_fibre D' D
  subst D'
  let τ := fun r => (γ r).symm
  have hτ : Acts D X.πN X.R τ := by
    intro r hr
    obtain ⟨h,P,hP,hd',_⟩ := hact r hr
    refine ⟨b r,?_⟩
    rw [twig,dite_eq_left h,show Head.part X.πN h=P.l from hP.symm]
    exact hd'
  obtain ⟨hhalf,hread⟩ := hn₀ n hn D X.R ιc τ hτ
  let Y := Triad.read ιc M α β ∘ D.genuine X.πN X.R
  have hi (j : CM.Disk (𝓞 W) (n+1)) :
      ‖(Return.picked σ ∘ D.genuine X.πN X.R) j‖≤1 :=
    (crossed X.o X.S hσ hp X.even D X.R j).1.le
  have ht (j) : ‖Triad.tag (σ.comp ιc) (δ:K₂) (Y j)‖≤1 := by
    have htest := sub_norm_le (disk_bdd τ _ hi j (tree (tame N).toList))
      ((hread j).trans (by norm_num : (2:ℝ)/3≤1))
    rw [sub_sub_cancel] at htest
    exact htest
  have hg : ∀g:cutGroup χ,∃ t, Shift (coord a) Y g t :=
    fun g => ⟨_,law_shift (law g) M α β D⟩
  choose b₀ hb₀ using integral_cross hG hg hχ hs ht
  refine ⟨hhalf,fun j=>⟨ht j,hG.bounded (ht j)⟩,⟨b,hb,τ,hτ,?_,?_⟩,b₀,hb₀,?_⟩
  · intro r hr j
    obtain ⟨_,_,_,hd',_⟩ := hact r hr
    have hj := translated D X.πN X.R ha X.even hu hd' (τ r j)
    rw [show γ r (τ r j)=j by simp [τ]] at hj
    rw [map_neg,hj,add_neg_cancel_right]
  · intro j
    have he' := (hG (Y j) (ht j)).2
    rw [norm_sub_rev] at he'
    have h₀ := (hread j)
    change ‖onDisk τ _ j _ - Triad.tag (σ.comp ιc) (δ:K₂) (Y j)‖≤2/3 at h₀
    have hx := add_norm_le h₀ (he'.trans (by norm_num : (1:ℝ)/2≤2/3))
    rw [sub_add_sub_cancel] at hx
    exact hx
  · intro η ζ hη hζ
    simp only [hb₀,spectral_pair (Nat.succ_pos n) hη hζ,Y]

end Ray
end ReciprocalSums.CrossPrime.Triad
