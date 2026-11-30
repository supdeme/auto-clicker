@echo off
setlocal
cd /d "%~dp0"

rem Start with pythonw.exe first so that no console window stays open.
where pythonw.exe >nul 2>nul
if not errorlevel 1 (
    start "" pythonw.exe "%~dp0auto_clicker.py"
    exit /b 0
)

rem Fallback: use python.exe when pythonw.exe is not available.
where python.exe >nul 2>nul
if not errorlevel 1 (
    start "" python.exe "%~dp0auto_clicker.py"
    exit /b 0
)

echo.
echo [ERROR] Python was not found on PATH.
echo.
echo Please install Python 3 from https://www.python.org/downloads/
echo and enable "Add python.exe to PATH" during installation.
echo.
pause
exit /b 1
