import ReciprocalSums.LocalConditions.Against
import ReciprocalSums.LocalConditions.Switch
/-! Additive closure before imposing the finite list of old Frobenius
vanishings. No single generator is required to vanish at any old switch. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace ReciprocalSums.DescentCohomology.Weave
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Descent ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.DescentCohomology.OddBound
open ReciprocalSums.EllipticCurves.Tower.Binary.Compass ReciprocalSums.EllipticCurves.Center Filter Finset
open scoped Classical Topology
local notation "O" => ℤ_[2]
variable {χ:Quad ℚ} {ℓ e:ℕ}
variable {I V J:Type} [AddCommGroup I] [CommRing V] [Algebra O V] [Fintype J]
    (M:Dial J V) {m:ℚ} (hm:m≠0) (hl:m≠1)
    {X X' Y:GI→V→+Geom m} {a:I→V} {b:GI→I}

theorem Thread.add (hx:Thread (cutGroup χ) a b e X) (hx':Thread (cutGroup χ) a b e X') :
    Thread (cutGroup χ) a b e (X+X') := by
  refine ⟨fun g hg v=>?_,fun v g=>?_,fun g hg f hf=>?_⟩
  · rw [Pi.add_apply,AddMonoidHom.add_apply,smul_add,hx.apt g hg,hx'.apt g hg,add_zero]
  · exact ((hx.near v g).and (hx'.near v g)).mono fun _ h=>congrArg₂ (·+·) h.1 h.2
  simp only [Pi.add_apply,hx.law _ hg _ hf,hx'.law _ hg _ hf,step_add]
  exact add_add_add_comm _ _ _ _

theorem Thread.null : Thread (cutGroup χ) a b e (0:GI→V→+Geom m) := by
  refine ⟨fun _ _ _=>smul_zero _,fun _ _=>Eventually.of_forall fun _=>rfl,fun g _ f _=>?_⟩
  apply AddMonoidHom.ext
  intro v
  rw [AddMonoidHom.add_apply,step_at]
  simp only [Pi.zero_apply,AddMonoidHom.zero_apply,act_zero,add_zero]

theorem split_at_sum (hx:Thread (cutGroup χ) a b e X)
    (hx':Thread (cutGroup χ) a b e X') (hy:Thread (cutGroup χ) a (-b) e Y)
    {v:Site} {z:GI} {S:Subgroup (Γ (atSite v))}
    (hv:∀g∈S,twistedRes v z g∈cutGroup χ)
    (hs:Split S (2^e) (localValue v z (cup M hm hl e a b X Y)))
    (hs':Split S (2^e) (localValue v z (cup M hm hl e a b X' Y))) :
    Split S (2^e) (localValue v z (cup M hm hl e a b (X+X') Y)) := by
  obtain ⟨u,hu,hs⟩:=hs
  obtain ⟨w,hw,hs'⟩:=hs'
  refine ⟨fun g=>u g*w g,fun g=>((hu g).and (hw g)).mono fun _ h=>congrArg₂ (·*·) h.1 h.2,
    fun g hg=>⟨?_,?_⟩⟩
  · rw [mul_pow,(hs g hg).1,(hs' g hg).1,one_mul]
  · intro f hf
    have h (g f:GI) (hg:g∈cutGroup χ) (hf:f∈cutGroup χ) :
        cup M hm hl e a b (X+X') Y g f=
          cup M hm hl e a b X Y g f*cup M hm hl e a b X' Y g f :=
      line_left M hm hl (hx.apt _ hg) (hx'.apt _ hg) (step_cap (hy.apt _ hf) _ _)
    have h₁:=(hs g hg).2 f hf
    have h₂:=(hs' g hg).2 f hf
    unfold localValue at h₁ h₂ ⊢
    rw [h _ _ (hv g hg) (hv f hf),map_mul,h₁,h₂]
    simp only [Descent.boundary,map_mul,div_eq_mul_inv,mul_inv]
    ac_rfl

theorem split_at_null (v:Site) (z:GI) (S:Subgroup (Γ (atSite v))) :
    Split S (2^e) (localValue v z (cup M hm hl e a b 0 Y)) := by
  refine ⟨fun _=>1,fun _=>Eventually.of_forall fun _=>rfl,fun g _=>⟨one_pow _,fun f _=>?_⟩⟩
  have h (g f:GI) : cup M hm hl e a b 0 Y g f=1 := by
    unfold cup line
    refine prod_eq_one fun j _=>?_
    rw [Pi.zero_apply,AddMonoidHom.zero_apply,pairing_flip,pairing,Symbols.at_null]
    exact inv_one
  unfold localValue
  rw [h,map_one]
  simp [Descent.boundary,actU]

/-- X has already paid the uniform scalar P. Each side may charge a further
fixed fee. The comparison on the old switches is explicitly *not* included. -/
structure Prepaid (χ:Quad ℚ) (a:I→V) (b:GI→I) (ℓ e C D:ℕ)
    (x y:GI) (old:Finset ℕ) (quiet:Set GI)
    (Y X:GI→V→+Geom m) : Prop where
  live : Thread (cutGroup χ) a b e X
  unram : ∀g∈quiet,∀v,X g v=0
  left : Split ⊤ (2^e) (localValue dyad x (cup M hm hl e a b (C • X) Y))
  right : Split ⊤ (2^e) (localValue dyad y (cup M hm hl e a b (D • X) Y))
  away : ∀q:ℕ,∀[Fact q.Prime],q≠2→q≠ℓ→q∉old→∀z:GI,
    Split (decomp (cutGroup χ) (site q) z) (2^e)
      (localValue (site q) z (cup M hm hl e a b X Y))

variable {x y:GI} {C D P:ℕ} {old:Finset ℕ} {quiet:Set GI}

theorem Prepaid.plus
    (ht:∀g,twistedRes dyad y g∈cutGroup χ) (hy:Thread (cutGroup χ) a (-b) e Y)
    (h:Prepaid M hm hl χ a b ℓ e C D x y old quiet Y X)
    (h':Prepaid M hm hl χ a b ℓ e C D x y old quiet Y X') :
    Prepaid M hm hl χ a b ℓ e C D x y old quiet Y (X+X') := by
  refine ⟨h.live.add h'.live,fun g hg v=>?_,?_,?_,?_⟩
  · rw [Pi.add_apply,AddMonoidHom.add_apply,h.unram _ hg,h'.unram _ hg,add_zero]
  · rw [smul_add]
    exact split_at_sum M hm hl (h.live.multiplied C) (h'.live.multiplied C) hy
      (fun g _=>both χ y ht x g) h.left h'.left
  · rw [smul_add]
    exact split_at_sum M hm hl (h.live.multiplied D) (h'.live.multiplied D) hy
      (fun g _=>ht g) h.right h'.right
  · intro q hq hn hs ho z
    exact split_at_sum M hm hl h.live h'.live hy (fun _ hg=>hg)
      (h.away q hn hs ho z) (h'.away q hn hs ho z)

theorem collect_rows (ht:∀g,twistedRes dyad y g∈cutGroup χ)
    (hy:Thread (cutGroup χ) a (-b) e Y)
    {T:Set (cutGroup χ→V→+Geom m)}
    (hf:∀z∈T,∃X:GI→V→+Geom m, (∀g:cutGroup χ,X g.val=P • z g) ∧
      Prepaid M hm hl χ a b ℓ e C D x y old quiet Y X)
    {w:cutGroup χ→V→+Geom m} (hw:w∈AddSubmonoid.closure T) :
    ∃X:GI→V→+Geom m, (∀g:cutGroup χ,X g.val=P • w g) ∧
      Prepaid M hm hl χ a b ℓ e C D x y old quiet Y X := by
  induction hw using AddSubmonoid.closure_induction with
  | mem z hz => exact hf z hz
  | zero =>
    refine ⟨0,fun _=>by simp,Thread.null,fun _ _ _=>rfl,?_,?_,?_⟩
    · rw [smul_zero];exact split_at_null M hm hl _ _ _
    · rw [smul_zero];exact split_at_null M hm hl _ _ _
    exact fun q _ _ _ _ z=>split_at_null M hm hl _ _ _
  | add z z' _ _ hz hz' =>
    obtain ⟨X,hX,h⟩:=hz
    obtain ⟨X',hX',h'⟩:=hz'
    refine ⟨X+X',fun g=>?_,Prepaid.plus M hm hl ht hy h h'⟩
    rw [Pi.add_apply,Pi.add_apply,hX,hX',smul_add]

end ReciprocalSums.DescentCohomology.Weave
end


/-! Two true dyadic embeddings plus all odd places other than the switch.
Allow one fixed nonzero integer payment at each dyadic place. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace ReciprocalSums.DescentCohomology.Weave
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Descent ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.DescentCohomology.OddBound
open ReciprocalSums.EllipticCurves.Tower.Binary.Compass ReciprocalSums.EllipticCurves.Center Filter Finset
open scoped Classical Topology
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
variable {χ:Quad ℚ} {ℓ e:ℕ}
def OtherOdd (χ:Quad ℚ) (ℓ N:ℕ) (c:GI→GI→(Ω ℚ)ˣ) : Prop :=
  ∀q:ℕ,∀[hq:Fact q.Prime],q≠ℓ→q≠2→∀z:GI,
    Split (decomp (cutGroup χ) (site q) z) N (localValue (site q) z c)

theorem away_two {x y:GI} {N:ℕ} {c:GI→GI→(Ω ℚ)ˣ}
    (hc:Cycle (cutGroup χ) N c) (ht:∀g,twistedRes dyad y g∈cutGroup χ) (hne:χ x≠χ y)
    (hx:Split ⊤ N (localValue dyad x c)) (hy:Split ⊤ N (localValue dyad y c))
    (ho:OtherOdd χ ℓ N c) : AwayInert χ ℓ N c := by
  intro q hq hq' z
  by_cases h:q=2
  · subst q
    change Split ((cutGroup χ).comap (twistedRes dyad z).toMonoidHom) N (localValue dyad z c)
    rw [onto (both χ y ht z)]
    by_cases he:χ z=χ x
    · have hz:z*x⁻¹∈cutGroup χ:=by
        change χ (z*x⁻¹)=1
        rw [map_mul,map_inv,he,mul_inv_cancel]
      simpa only [inv_mul_cancel_right] using transfer hc hz dyad (both χ y ht x) hx
    have he' : χ z=χ y:=by
      rcases Int.units_eq_one_or (χ z) with hz|hz <;>
      rcases Int.units_eq_one_or (χ x) with hx|hx <;>
      rcases Int.units_eq_one_or (χ y) with hy|hy <;> simp_all
    have hz:z*y⁻¹∈cutGroup χ:=by
      change χ (z*y⁻¹)=1
      rw [map_mul,map_inv,he',mul_inv_cancel]
    simpa only [inv_mul_cancel_right] using transfer hc hz dyad ht hy
  exact ho q hq' h z

variable {I V J:Type} [AddCommGroup I] [CommRing V] [Algebra O V] [Fintype J]
    (M:Dial J V) {m:ℚ} (hm:m≠0) (hl:m≠1)
    {X Y:GI→V→+Geom m} {a:I→V} {b:GI→I}

theorem cup_nsmul (hx:Thread (cutGroup χ) a b e X)
    (hy:Thread (cutGroup χ) a (-b) e Y)
    {g f:GI} (hg:g∈cutGroup χ) (hf:f∈cutGroup χ) (B:ℕ) :
    cup M hm hl e a b (B • X) Y g f=(cup M hm hl e a b X Y g f)^B := by
  unfold cup
  rw [Pi.smul_apply]
  induction B with
  | zero =>
    rw [zero_nsmul,pow_zero,line]
    refine prod_eq_one fun j _=>?_
    rw [AddMonoidHom.zero_apply,pairing_flip,pairing,Symbols.at_null]
    exact inv_one
  | succ B ih =>
    rw [succ_nsmul,pow_succ,line_left M hm hl (fun v=>by
      rw [AddMonoidHom.nsmul_apply,smul_comm,hx.apt g hg,smul_zero])
      (hx.apt g hg) (step_cap (hy.apt f hf) _ _),ih]

theorem local_nsmul (hx:Thread (cutGroup χ) a b e X)
    (hy:Thread (cutGroup χ) a (-b) e Y)
    {v:Site} {z:GI} {g f:Γ (atSite v)}
    (hg:twistedRes v z g∈cutGroup χ) (hf:twistedRes v z f∈cutGroup χ) (B:ℕ) :
    localValue v z (cup M hm hl e a b (B • X) Y) g f=
      (localValue v z (cup M hm hl e a b X Y) g f)^B := by
  unfold localValue
  rw [cup_nsmul M hm hl hx hy hg hf,map_pow]

theorem mul_split (hx:Thread (cutGroup χ) a b e X)
    (hy:Thread (cutGroup χ) a (-b) e Y)
    {v:Site} {z:GI} {S:Subgroup (Γ (atSite v))}
    (hv:∀g∈S,twistedRes v z g∈cutGroup χ)
    (hs:Split S (2^e) (localValue v z (cup M hm hl e a b X Y))) (B:ℕ) :
    Split S (2^e) (localValue v z (cup M hm hl e a b (B • X) Y)) := by
  obtain ⟨u,hu,hs⟩:=hs
  refine ⟨fun g=>(u g)^B,fun g=>(hu g).mono fun f h=>congrArg (·^B) h,fun g hg=>⟨?_,?_⟩⟩
  · rw [←pow_mul,mul_comm,pow_mul,(hs g hg).1,one_pow]
  · intro f hf
    rw [local_nsmul M hm hl hx hy (hv g hg) (hv f hf),(hs g hg).2 f hf]
    simp only [Descent.boundary,div_pow,mul_pow,map_pow]

theorem paid_at {z:GI} (hz:∀g,twistedRes dyad z g∈cutGroup χ)
    (ha:Wave e a) (hx:Thread (cutGroup χ) a b e X) (hy:Thread (cutGroup χ) a (-b) e Y)
    {u t:G₂→I} (hu:Hand u) (ht:Hand t) (ho:∀g,u g+t g=0)
    (hr:b ∘ twistedRes dyad z=u)
    (X₀ Y₀:G₂→Tangent V (m:k₂) e)
    (hX:∀g v,restrictAt dyad z X g v=(X₀ g v).val)
    (hY:∀g v,restrictAt dyad z Y g v=(Y₀ g v).val)
    {B:ℕ} (hp:neutral e (B • (M.pair (place_ne_zero dyad hm)
      (place_ne_one dyad hl) ha hu ht ho).cup X₀ Y₀)) :
    Split ⊤ (2^e) (localValue dyad z (cup M hm hl e a b (B • X) Y)) := by
  let hne:(m:k₂)≠0:=place_ne_zero dyad hm
  let hne':(m:k₂)≠1:=place_ne_one dyad hl
  have hh : (fun g f=>((M.pair hne hne' ha hu ht ho).cup X₀ Y₀ g f).toMul)=
      localValue dyad z (cup M hm hl e a b X Y) := by
    rw [cup_at M hm hl dyad z hne hne',hr]
    change (fun g f=>((M.pair hne hne' ha hu ht ho).cup X₀ Y₀ g f).toMul)=
      cup M hne hne' e a u (restrictAt dyad z X) (restrictAt dyad z Y)
    funext g f
    change (M.chord hne hne' e (X₀ g)
      (spin a t (m:k₂) e g (Y₀ f))).toMul=_
    rw [M.chord_value,toMul_sum]
    change _=∏j,pairing hne hne' e (restrictAt dyad z X g (M.b j))
      (step (m:k₂) (a (-u g)) g (restrictAt dyad z Y f) (M.c j))
    refine prod_congr rfl fun j _=>?_
    have heq:-u g=t g:=(eq_neg_of_add_eq_zero_right (ho g)).symm
    erw [step_at,hX,hY,heq]
    rfl
  rw [neutral_iff] at hp
  suffices h:(fun g f=>((B • (M.pair hne hne' ha hu ht ho).cup X₀ Y₀) g f).toMul)=
      localValue dyad z (cup M hm hl e a b (B • X) Y) by rw [←h];exact hp
  funext g f
  rw [Pi.smul_apply,Pi.smul_apply,local_nsmul M hm hl hx hy (hz g) (hz f)]
  exact congrArg (·^B) (congrFun (congrFun hh g) f)

theorem away_two_paid {x y:GI} {C D:ℕ} (ha:Wave e a) (hb:Braid.Motion (cutGroup χ) b)
    (hx:Thread (cutGroup χ) a b e X) (hy:Thread (cutGroup χ) a (-b) e Y)
    (ht:∀g,twistedRes dyad y g∈cutGroup χ) (hne:χ x≠χ y)
    (hc:Split ⊤ (2^e) (localValue dyad x (cup M hm hl e a b (C • X) Y)))
    (hd:Split ⊤ (2^e) (localValue dyad y (cup M hm hl e a b (D • X) Y)))
    (ho:OtherOdd χ ℓ (2^e) (cup M hm hl e a b X Y)) :
    AwayInert χ ℓ (2^e) (cup M hm hl e a b ((C*D) • X) Y) := by
  apply away_two (cycle M hm hl ha hb (hx.multiplied _) hy) ht hne
  · rw [Nat.mul_comm,mul_smul]
    exact mul_split M hm hl (hx.multiplied C) hy (fun g _=>both χ y ht x g) hc D
  · rw [mul_smul]
    exact mul_split M hm hl (hx.multiplied D) hy (fun g _=>ht g) hd C
  intro q hq hq' ho' z
  exact mul_split M hm hl hx hy (fun _ hg=>hg) (ho q hq' ho' z) _

end ReciprocalSums.DescentCohomology.Weave
end
