@echo off
setlocal
cd /d "%~dp0" || exit /b 1
set "PYTHONOPTIMIZE="
call :run
set "rc=%errorlevel%"
echo.
echo Exit code: %rc%
pause
exit /b %rc%

:run
call :findpy
if defined PYEXE goto launch
where winget >nul 2>&1 || (echo Install Microsoft App Installer for WinGet, then retry. & exit /b 1)
winget install --source winget --exact --id Python.Python.3.12 --scope user
if errorlevel 1 exit /b 1
call :findpy
if not defined PYEXE (echo Python not yet visible. Reopen this launcher. & exit /b 1)
:launch
"%PYEXE%" %PYARG% -I -B -u -X utf8 runner.py
exit /b %errorlevel%

:findpy
set "PYEXE="
set "PYARG="
py -3 -I -c "import sys;sys.exit(sys.version_info < (3,10))" >nul 2>&1
if not errorlevel 1 (
  set "PYEXE=py"
  set "PYARG=-3"
  exit /b 0
)
if exist "%LOCALAPPDATA%\Programs\Python\Python312\python.exe" (
  set "PYEXE=%LOCALAPPDATA%\Programs\Python\Python312\python.exe"
  exit /b 0
)
for /f "delims=" %%A in ('where python.exe 2^>nul ^| findstr /i /v WindowsApps') do (
  "%%A" -I -c "import sys;sys.exit(sys.version_info < (3,10))" >nul 2>&1
  if not errorlevel 1 (
    set "PYEXE=%%A"
    exit /b 0
  )
)
exit /b 0
