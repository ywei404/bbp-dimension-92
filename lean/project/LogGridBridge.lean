import LogGridCRT

/-! # Reconstruction of dyadic coefficient arrays from orbit data -/
noncomputable section
namespace BBP.LogGrid.CRT
open Polynomial Finset BBP.Zero BBP.Zero.Images
open BBP.Transform BBP.Analytic BBP.Prime13 BBP.SmallKernel BBP.Upper
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def complement : Row := [281474976710656,562949953421312,703687441776640,703687441776640,633318697598976,562949953421312,457396837154816,351843720888320,263882790666240,193514046488576,140737488355328,96757023244288,65970697666560,43980465111040,28587302322176,17592186044416,9895604649984,5497558138880,2748779069440,1099511627776,0,-549755813888,-687194767360,-687194767360,-549755813888,-412316860416,-274877906944,-171798691840,-103079215104,-51539607552,-25769803776,-8589934592,0,4294967296,6442450944,6442450944,6442450944,5368709120,4294967296,3221225472,2415919104,1879048192,1342177280,939524096,603979776,402653184,268435456,167772160,117440512,83886080,67108864,50331648,37748736,29360128,20971520,14680064,9437184,6291456,4194304,2621440,1572864,786432,393216,131072,0,-65536,-98304,-98304,-98304,-81920,-65536,-49152,-32768,-20480,-10240,-4096,0,2048,2560,2560,2304,2048,1664,1280,960,704,512,352,240,160,104,64,36,20,10,4,1]

theorem factor_test :
    times library complement = (-(2^60)) :: (List.replicate 119 0 ++ [1]) := by
  decide +kernel

private theorem ev_binom (k : ℕ) (y : ℂ) :
    ev (List.replicate k 0 ++ [1]) y = y^k := by
  induction k with
  | zero => simp [ev]
  | succ k ih => simp [List.replicate_succ,ev,ih,pow_succ']

def asPoly (h : ℕ) : Row → ℂ[X]
  | [] => 0
  | a::q => C (a:ℂ) + Polynomial.X^h*asPoly h q

theorem eval_asPoly (p : Row) (h : ℕ) (x : ℂ) :
    (asPoly h p).eval x = ev p (x^h) := by
  induction p with
  | nil => simp [ev,asPoly]
  | cons a p ih => simp [ev,asPoly,ih]

theorem factor (h : ℕ) : B (120*h) (2^60) = packet h * asPoly h complement := by
  apply Polynomial.funext
  intro x
  rw [B_eval,eval_mul,eval_asPoly,← ev_library,← ev_times,factor_test,ev,ev_binom,
    Nat.mul_comm 120 h,pow_mul]
  push_cast
  ring

variable {h : ℕ} {p q : Row}

theorem nonzero (hh : 0 < h) : packet h ≠ 0 ∧ asPoly h complement ≠ 0 := by
  have hn := B_ne (show 0 < 120*h by positivity) (2^60)
  rw [factor,mul_ne_zero_iff] at hn
  exact hn

def block (h : ℕ) (p : Row) (j : ℕ) : ℚ :=
  if 0 < j ∧ h ∣ j-1 ∧ (j-1)/h < 120 then -((120*h:ℕ):ℚ) * atQ p ((j-1)/h)
  else 0

theorem block_packet (hh : 0 < h) (p : Row) :
    block h p = Endpoint.packet 120 h (atQ p) := by
  funext j
  rw [block,Endpoint.packet]
  split
  next h₁ =>
    obtain ⟨hj,hd,hk⟩ := h₁
    rw [sum_eq_single_of_mem _ (mem_range.mpr hk)]
    · rw [ite_eq_left (show j = Rank.apart h ((j-1)/h) by
        rw [Rank.apart,Nat.mul_div_cancel' hd]; omega)]
    intro k _ hn
    refine ite_eq_right ?_
    intro he
    apply hn
    rw [he,Rank.apart,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ hh]
  next h₁ =>
    rw [sum_eq_zero,mul_zero]
    intro k hk
    refine ite_eq_right ?_
    intro he
    apply h₁
    rw [he,Rank.apart,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ hh]
    exact ⟨by omega,dvd_mul_right _ _,mem_range.mp hk⟩

theorem block_sum (hh : 0 < h) (hl : p.length ≤ 120)
    (hd : p = times complement q)
    (hm : M (packet h) (fun x => x * ev p (x^h)) = 0) :
    HasSum (term 1 (2^60) (120*h) (block h p)) 0 := by
  have hn : 0 < 120*h := by positivity
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (2^60:ℂ) hn
  have hr : t⁻¹ ≠ 0 := by
    have : t ≠ 0 := fun e => (by rw [e,zero_pow hn.ne'] at ht; norm_num at ht)
    exact inv_ne_zero this
  have hz := Complex.isPrimitiveRoot_exp (120*h) hn.ne'
  let z := Complex.exp (2*Real.pi*Complex.I/(120*h:ℕ))
  have hz' : IsPrimitiveRoot z (120*h) := hz
  have hs := raw_hasSum hn (by norm_num : 1 < |(2:ℚ)^60|) hz'
    (show (t⁻¹)^(120*h) = (((2:ℚ)^60:ℚ):ℂ)⁻¹ by rw [inv_pow,ht];norm_num)
    (Endpoint.packet 120 h (atQ p))
  let f : ℂ → ℂ := fun x => x * ev p (x^h)
  have hx (i) : (Transfer.endpoint (120*h) t⁻¹ z i)^(120*h) = 2^60 := by
    rw [Transfer.endpoint_pow hz',inv_inv,ht]
  obtain ⟨hP,hQ⟩ := nonzero hh
  have h0 : M (asPoly h complement) f = 0 := by
    have hc : M (asPoly h complement) f = M (asPoly h complement) (fun _ => 0 * (1:ℂ)) := by
      apply M_congr hQ
      intro x hx'
      rw [eval_asPoly] at hx'
      simp [f,hd,ev_times,hx']
    rw [hc,M_mul_left,zero_mul]
  have he : M (B (120*h) (2^60)) f = 0 := by
    rw [factor,M_mul hP hQ,h0,add_zero]
    exact hm
  rw [B_mass hn (Transfer.endpoint_inj hz' hr) hx f] at he
  have hf (α : ℂ) : rawWeight (120*h) (Endpoint.packet 120 h (atQ p)) α =
      f α⁻¹ := by
    rw [Endpoint.packet_eval (by decide) hh]
    unfold f
    rw [ev_poly p _ _ hl,inv_pow]
  simp only [Transfer.endpoint,inv_inv] at he
  simp only [hf] at hs
  rw [he] at hs
  rw [block_packet hh]
  exact Complex.hasSum_ofReal.mp (by simpa using hs)

theorem block_mem (hh : 0 < h) (hs : HasSum (term 1 (2^60) (120*h) (block h p)) 0) :
    array (120*h) (block h p) ∈ compact 2 1 h 60 1 := by
  apply (mem_compact (by norm_num)).mpr
  constructor
  · rw [block_packet hh,Nat.cast_one]
    exact Endpoint.packet_residue _ _ _
  · rw [show (↑(2:ℕ):ℚ)/↑(1:ℕ) = 2 by norm_num]
    exact hs

#print axioms block_sum
#print axioms block_mem
end BBP.LogGrid.CRT
end