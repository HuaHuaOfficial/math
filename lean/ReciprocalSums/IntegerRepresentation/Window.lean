import ReciprocalSums.IntegerRepresentation.Assembly

/-! One simultaneous residue pair and one real neighborhood, fixed before
the scale. This is an existence witness, not a partition of the parameters.
Use the five original weights and the existing CRT and extraction theorems. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.IntegerRepresentation
open ReciprocalSums.EllipticCurves ReciprocalSums.Diophantine.Plan ReciprocalSums.Diophantine.Grid ReciprocalSums.Diophantine.Raw ReciprocalSums.Diophantine.Rectangle ReciprocalSums.Diophantine.Scaled ReciprocalSums.Diophantine.Cell
open ReciprocalSums.Diophantine.Residue ReciprocalSums.Diophantine.Selected ReciprocalSums.Diophantine.Parity ReciprocalSums.Count

structure Window (N : ℕ) where
  R : ℕ
  M : ℕ
  k : ℕ
  d : ℕ
  p : ℕ
  q : ℕ
  Q : ℕ
  a : ℕ
  b : ℕ
  t : ℚ
  η : ℚ
  plan : Plan (K₀ N) R M k d p q Q
  residue : ∀ X Y : ℕ, X ≡ a [MOD (base d q Q)^3] → Y ≡ b [MOD (base d q Q)^3] →
      YData (K₀ N) R M d (base d q Q) Y p ∧
      (∀ r : ℕ, r.Prime → r∣base d q Q → AtPrime M k d Q X Y r) ∧
      (∀ r : ℕ, r.Prime → r∣Q → Mark M d X Y r)
  strict : Strict (K₀ N) t η
  band : Band (K₀ N) t η (ε₀ N)

theorem window_exists (N : ℕ) (hN : 3 ≤ N) : Nonempty (Window N) := by
  have hk : 32 ≤ K₀ N := by unfold K₀; omega
  have hd : 4 ∣ K₀ N := dvd_mul_right _ _
  have hk' : 0 < (K₀ N : ℚ) := by exact_mod_cast (show 0 < K₀ N by omega)
  have he : 0 < ε₀ N := by unfold ε₀ width; positivity
  obtain ⟨R,M,k,d,p,q,Q,a,b,hp,hc⟩ := uniform_cells hk hd
  obtain ⟨t,η,ht,hb⟩ := strict_band hk he
  exact ⟨R,M,k,d,p,q,Q,a,b,t,η,hp,hc,ht,hb⟩

def chosen (N : ℕ) (hN : 3 ≤ N) : Window N := Classical.choice (window_exists N hN)

/-- Fixed-witness projection; no prime is chosen here. -/
theorem project_witness {K M k d Q L a b x Y X U V W : ℕ} {t η ε : ℚ} {H : ℝ}
    (h : Admissible K M k d Q L a b) (hb : Band K t η ε) (hH : 0 < H)
    (hi : Inside t η ((x:ℝ)/H) ((Y:ℝ)/H))
    (s : RawPrime K L (Cx M d*L^3) (Cx M d) (2*M) (2*M*Q) (Cx M d*a) b x Y X U V W) :
    Selected M k d Q L a b ε X Y U V W := by
  obtain ⟨h14,hsmall⟩ := pull_band hb hH hi
  obtain ⟨hbn,han⟩ := weight_nz h
  have hn : (2:ℤ)*M≠0 := by exact_mod_cast hbn
  have hbf : 0<(2:ℝ)*M := by exact_mod_cast Nat.pos_of_ne_zero hbn
  have hx : X ≡ a [MOD L^3] := by
    have hc := s.xc
    rw [s.xeq] at hc
    exact Nat.ModEq.mul_left_cancel' han hc
  have hs : x = scale M d X := s.xeq
  obtain ⟨hv,hf⟩ := identities (d:=d) (X:=X) (Y:=Y) h.weight
  rw [←hs] at hv hf
  have hu : u M d X Y = U := by unfold u; rw [←hs]; exact s.ueq
  have hv' : v k d X Y = V := by
    apply mul_left_cancel₀ hn
    rw [←hv]
    exact_mod_cast s.veq
  have hf' : phi M k d X Y = (Q:ℤ)*W := by
    apply mul_left_cancel₀ hn
    rw [←hf,←mul_assoc]
    change F K x Y = 2*(M:ℤ)*Q*W
    exact_mod_cast s.feq
  have eu : U+Y=scale M d X := by
    unfold u at hu
    exact_mod_cast (sub_eq_iff_eq_add.mp hu).symm
  have ev : V+d^2*X=k*Y := by
    unfold v at hv'
    exact_mod_cast (sub_eq_iff_eq_add.mp hv').symm
  have ew : Q*W+16*d^2*X*Y=U*V := by
    unfold phi at hf'
    rw [hu,hv'] at hf'
    exact_mod_cast (sub_eq_iff_eq_add.mp hf').symm
  refine ⟨hx,s.yc.of_mul_left _,s.xp,s.yp,s.up,s.vp,s.wp,s.apart,
    s.outside,eu,ev,ew,hs ▸ h14,?_⟩
  have hfR : (F K x Y:ℝ)=2*(M:ℝ)*Q*W := by exact_mod_cast s.feq
  have huR : (x:ℝ)-Y=U := by exact_mod_cast s.ueq
  have hvR : (K:ℝ)*Y-x=2*(M:ℝ)*V := by exact_mod_cast s.veq
  rw [hfR,huR,hvR] at hsmall
  have hsm : (Q:ℝ)*W<(ε:ℝ)*(U*V) := by
    apply (mul_lt_mul_iff_right₀ hbf).mp
    linarith
  apply (div_lt_iff₀ (show (0:ℚ)<((U*V:ℕ):ℚ) by exact_mod_cast Nat.mul_pos s.up.pos s.vp.pos)).mpr
  exact_mod_cast hsm

namespace Window
variable {N : ℕ} (w : Window N)

def L := base w.d w.q w.Q
def A := Cx w.M w.d
def B := 2*w.M
def C := 2*w.M*w.Q

lemma admiss : Admissible (K₀ N) w.M w.k w.d w.Q w.L w.a w.b :=
  admissible w.plan (fun X Y hx hy => (w.residue X Y hx hy).2.1)

lemma raw : RawLocal (K₀ N) w.L (w.A*w.L^3) w.A w.B w.C (w.A*w.a) w.b :=
  raw_local w.admiss

def support (H : ℝ) := box (w.A*w.L^3) (w.A*w.a) w.b w.t w.η H
def weight (z : ℕ × ℕ) := wt (K₀ N) w.A w.B w.C z
def total (H : ℝ) := mass (K₀ N) (w.A*w.L^3) w.A w.B w.C (w.A*w.a) w.b w.t w.η H
def mu (z : ℕ × ℕ) : ℚ :=
  ratio w.Q ((F (K₀ N) z.1 z.2).toNat / w.C)
    ((z.1:ℤ)-z.2).toNat (((K₀ N:ℤ)*z.2-z.1).toNat / w.B)

theorem sample_at {H : ℝ} (hh : 0 < H) (z : ℕ × ℕ)
    (hz : z ∈ w.support H) (hw : 0 < w.weight z) : Sample (K₀ N) (ε₀ N) (w.mu z) := by
  obtain ⟨x,y⟩ := z
  obtain ⟨hx,hy,hi⟩ := (mem_box hh).mp hz
  have s := project_witness w.admiss w.band hh hi (weight_to_raw w.raw hx hy hw)
  obtain ⟨hd,-,hm⟩ := w.residue _ _ s.xclass s.yclass
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,w.plan,s,hd,hm,rfl⟩

theorem sample_of_total {H : ℝ} (hh : 0 < H) (ht : 0 < w.total H) :
    ∃ m : ℚ, Sample (K₀ N) (ε₀ N) m := by
  obtain ⟨z,hz,hw⟩ := G5.RootSieveAssembly.exists_positive_term (w.support H) w.weight ht
  exact ⟨_,w.sample_at hh z hz hw⟩

end Window

def OneMass : Prop :=
  ∀ (N : ℕ) (hN : 3 ≤ N), ∃ H : ℝ, 0 < H ∧ 0 < (chosen N hN).total H

theorem localize_mass
    (hp : ∀ K : ℕ, 32≤K → 4∣K → ReciprocalSums.Count.PositiveMass K) : OneMass := by
  intro N hN
  let w := chosen N hN
  exact hp _ w.plan.low w.plan.four _ _ _ _ _ _ _ w.raw _ _ w.strict

theorem one_selection_of_mass (hp : OneMass) : OneSelection := by
  intro N hN
  obtain ⟨H,hh,ht⟩ := hp N hN
  exact (chosen N hN).sample_of_total hh ht

end ReciprocalSums.IntegerRepresentation
