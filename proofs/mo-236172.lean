import OMAStatements.S_mo_236172
-- Upstream: lefttosolve statements/mo-236172.lean (declaration OMA.S_mo_236172.main), statement PR #165930
-- Credit: @TataSatyaPratheek
theorem OMA.solution : type_of% @OMA.S_mo_236172.main := by
  rintro ⟨C, hC⟩
  set c := C 1 with hc
  set e : ℝ := 1 / (c ^ 2 + 4) with he
  have he0 : 0 < e := by positivity
  have he' : e * (c ^ 2 + 4) = 1 := by rw [he]; field_simp
  have he1 : e ≤ 1 / 4 := by nlinarith [sq_nonneg c]
  set b := Real.sqrt (1 - e ^ 2) with hb
  have hb2 : b ^ 2 = 1 - e ^ 2 := Real.sq_sqrt (by nlinarith)
  have hb0 : 0 < b := Real.sqrt_pos.mpr (by nlinarith)
  have hb1 : b ≤ 1 := by nlinarith
  have hbhalf : 1 / 2 ≤ b := by nlinarith
  have h := hC e b he0 hb0
  have hd : Real.sqrt (e ^ 2 + b ^ 2) = 1 := by rw [hb2]; simp
  rw [hd, ← hc] at h
  have hL : 1 < Real.sqrt (2 * (e + b)) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith
  have hsq : (c * Real.sqrt (e * b)) ^ 2 = c ^ 2 * (e * b) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hce : c ^ 2 * e < 1 := by nlinarith [sq_nonneg c]
  have hR : (c * Real.sqrt (e * b)) ^ 2 < 1 := by
    rw [hsq]; nlinarith [sq_nonneg c, mul_nonneg (sq_nonneg c) he0.le]
  nlinarith
